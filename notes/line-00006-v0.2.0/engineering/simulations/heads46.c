/* C17 queue replay. Input is a generated trace, not live traffic. */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "check %d: %s\n", __LINE__, #x); exit(2); } } while (0)
#ifdef DEBUG
#define VERIFY CHECK
#else
#define VERIFY(x) ((void)0)
#endif

typedef uint32_t U;
typedef int64_t I;
enum { FLAT, HEAD, RUN, MODES };
enum { GREEDY, GUARD, CERT, POLICIES };
typedef struct { I release; U id, src, dest; } Input;
typedef struct { I tick; U edge, winner, count; } Step;
typedef struct { Input *in; Step *steps; U cap; } Trace;
typedef struct { I raw; U id, src, dest, next; } Node;
typedef struct {
    U size, len, free, last, peak, lower, b0;
    I tags[8];
    U freq[8];
    Node *pool;
    U *heap, *tails;
} Queue;
typedef struct {
    uint64_t visits, starts, links, replacements, evictions, lookups, updates;
    U peak, heads;
} Stats;
typedef struct { double setup, service, total; } Split;
typedef struct { Split cpu, wall; uint64_t digest; } Sample;
typedef struct { clock_t cpu; struct timespec wall; } Stamp;
static volatile uint64_t sink;

static void *allocate(size_t n, size_t width) {
    CHECK(n && n <= SIZE_MAX / width);
    void *p = malloc(n * width);
    CHECK(p);
    return p;
}

/* Decimal text, four small fields per line at most. Bound every input before
   arithmetic. Times in [-1e9,1e9], k<=512, packets<=1e5, hops<=1e6. */
static void fields(I *a, int n) {
    char line[128];
    CHECK(fgets(line, sizeof line, stdin) && strchr(line, '\n'));
    char *s = line;
    for (int i = 0; i < n; ++i) {
        char *end;
        errno = 0;
        long long v = strtoll(s, &end, 10);
        CHECK(!errno && end != s && v >= -1000000000LL && v <= 1000000000LL);
        a[i] = (I)v;
        s = end;
    }
    CHECK(*s == '\n');
}

static Trace read_trace(U k, U packets, U hops) {
    Trace t = {allocate(hops, sizeof(Input)), allocate(hops, sizeof(Step)), 0};
    U pos = 0, depth = 0, prev = 0;
    for (U z = 0; z < hops; ++z) {
        I a[4];
        fields(a, 4);
        CHECK(a[0] >= prev && a[0] < k && a[2] >= 0 && a[2] < packets);
        CHECK(a[3] >= 0 && a[3] <= hops-pos);
        Step x = {(I)a[1], (U)a[0], (U)a[2], (U)a[3]};
        if (x.edge != prev) CHECK(!depth);
        prev = x.edge;
        t.steps[z] = x;
        depth += x.count;
        CHECK(depth && depth <= packets);
        if (depth > t.cap) t.cap = depth;
        --depth;
        for (U j = 0; j < x.count; ++j) {
            fields(a, 4);
            CHECK(a[1] >= 0 && a[1] < packets && a[2] >= 0 && a[2] <= prev);
            CHECK(a[3] > prev && a[3] <= k);
            t.in[pos++] = (Input){a[0], (U)a[1], (U)a[2], (U)a[3]};
        }
    }
    CHECK(!depth && pos == hops);
    return t;
}

static inline I floor_div(I a, I b) {
    return a/b - (a%b < 0);
}

/* Gap floor(u/w)-floor(a/w)>=h implies (h-1)w < u-a.
   Halve the candidate once if the largest candidate fails. */
static inline I width(I u, I a, I h) {
    if (u-a < h) return 0;
    uint64_t x = (uint64_t)((u-a-1)/(h-1));
    uint64_t w = 1;
    while (w <= x/2) w *= 2;
    I b = (I)w;
    return floor_div(u,b)-floor_div(a,b) >= h ? b : b/2;
}

static inline int before(const Node *p, const Node *q) {
    return p->raw < q->raw || (p->raw == q->raw && p->id < q->id);
}

/* One-based node handles; zero is the list terminator. */
static inline void place(Queue *q, U at, U item) {
    U *a = q->heap;
    const Node *p = q->pool;
    while (at && before(p+item, p+a[(at-1)/2])) {
        a[at] = a[(at-1)/2];
        at = (at-1)/2;
    }
    while (2*at+1 < q->len) {
        U child = 2*at+1;
        if (child+1 < q->len && before(p+a[child+1],p+a[child])) ++child;
        if (!before(p+a[child], p+item)) break;
        a[at] = a[child];
        at = child;
    }
    a[at] = item;
}

static inline U flow(const Node *p, U k) { return p->src*k+p->dest-1; }

static inline void add(Queue *q, Input in, U k, U edge, int policy, int mode, Stats *st) {
    U id = q->free;
    q->free = q->pool[id].next;
    Node *p = &q->pool[id];
    *p = (Node){in.release-24*(I)in.dest, in.id, in.src, in.dest, 0};
    ++q->size;
    if (policy != GREEDY && p->dest > q->peak) q->peak = p->dest;
    if (policy == CERT) {
        I stamp = floor_div(p->raw,24);
        U j = (U)((uint64_t)stamp & 7U);
        if (st) ++st->updates;
        if (q->freq[j] && q->tags[j] != stamp) {
            if (st) ++st->evictions;
            q->freq[j] = 0;
        }
        q->tags[j] = stamp;
        U value = ++q->freq[j];
        if (p->dest-edge > value) value = p->dest-edge;
        if (value > q->lower) {
            q->lower = value;
            while (q->b0 < value) q->b0 *= 2;
        }
    }
    U tail = 0;
    if (mode == HEAD) {
        U key = flow(p,k);
        tail = q->tails[key];
        q->tails[key] = id;
        if (st) ++st->lookups;
        VERIFY(!tail || before(q->pool+tail,p));
    } else if (mode == RUN) {
        const Node *last = q->pool + q->last;
        if (q->last && last->dest == p->dest && before(last,p)) tail = q->last;
        q->last = id;
    }
    if (tail) {
        q->pool[tail].next = id;
        if (st) ++st->links;
    } else {
        U pos = q->len++;
        if (!pos) q->heap[0] = id;
        else place(q,pos,id);
        if (st) ++st->starts;
    }
}

static inline U choose(const Queue *q, I tick, U edge, int policy, Stats *st) {
    if (policy == GREEDY || q->len == 1) return 0;
    const Node *p = q->pool, *g = p+q->heap[0];
    if (g->dest == q->peak) return 0;
    I u = floor_div(tick,24)-edge, a = floor_div(g->raw,24);
    if (policy == CERT && floor_div(u,q->b0)-floor_div(a,q->b0) < 2) return 0;
    I h = policy == CERT ? 2 : 3;
    I w = width(u,a,h);
    if (!w || floor_div(u,w)-floor_div(a,w) != h) return 0;
    I limit = (floor_div(a,w)+1)*w*24;
    U best = 0, stack[32], n = 0;
    stack[n++] = 1;
    if (q->len > 2) stack[n++] = 2;
    while (n) {
        U j = stack[--n];
        const Node *x = p+q->heap[j], *y = p+q->heap[best];
        if (st) ++st->visits;
        if (x->raw >= limit) continue;
        if (x->dest > y->dest || (x->dest == y->dest && before(x,y))) best = j;
        if (2*j+1 < q->len) stack[n++] = 2*j+1;
        if (2*j+2 < q->len) stack[n++] = 2*j+2;
    }
    return best;
}

static inline U pop(Queue *q, U pos, U k, int mode, Stats *st) {
    U id = q->heap[pos];
    Node *p = q->pool+id;
    if (p->next) {
        place(q,pos,p->next);
        if (st) ++st->replacements;
    } else {
        if (mode == HEAD) q->tails[flow(p,k)] = 0;
        if (mode == RUN && q->last == id) q->last = 0;
        --q->len;
        if (pos < q->len) place(q,pos,q->heap[q->len]);
    }
    --q->size;
    p->next = q->free;
    q->free = id;
    return p->id;
}

static inline Stamp stamp(void) {
    Stamp s;
    s.cpu = clock();
    CHECK(s.cpu != (clock_t)-1 && timespec_get(&s.wall,TIME_UTC) == TIME_UTC);
    return s;
}

static double wall(Stamp s, Stamp origin) {
    return difftime(s.wall.tv_sec,origin.wall.tv_sec)*1e9
           + (double)s.wall.tv_nsec - (double)origin.wall.tv_nsec;
}

static Split split(double a, double b, double c, double d) {
    CHECK(a <= b && b <= c && c <= d);
    return (Split){b-a, c-b, d-a};
}

/* Replay one router at a time; its arena is reused across edges in this trace.
   The same high-water capacity is reserved in every representation. */
static Sample once(const Trace *tr, U k, U hops, int policy, int mode, Stats *st) {
    Stamp a = stamp();
    Queue q = {0};
    q.pool = allocate(tr->cap+1, sizeof(Node));
    q.heap = allocate(tr->cap, sizeof(U));
    if (mode == HEAD) {
        q.tails = allocate(k*k, sizeof(U));
        memset(q.tails, 0, k*k*sizeof(U));
    }
    q.free = 1;
    for (U i=1; i<=tr->cap; ++i) q.pool[i].next = i == tr->cap ? 0 : i+1;
    Stamp b = stamp();
    U input = 0;
    uint64_t hash = 1;
    for (U z = 0; z < hops; ++z) {
        Step step = tr->steps[z];
        if (!z || step.edge != tr->steps[z-1].edge) {
            CHECK(!q.size && !q.len);
            /* Drained queues have already returned every node and cleared tails. */
            VERIFY(!q.last && q.free);
            q.peak = step.edge;
            q.lower = q.b0 = 1;
            memset(q.freq, 0, sizeof q.freq);

        }
        for (U r=0; r<step.count; ++r) {
            VERIFY(q.free && q.free <= tr->cap);
            add(&q,tr->in[input++],k,step.edge,policy,mode,st);
        }
        if (st && q.size > st->peak) st->peak = q.size;
        if (st && q.len > st->heads) st->heads = q.len;
        VERIFY(q.len && q.len <= q.size && q.size <= tr->cap);
        U pos = choose(&q,step.tick,step.edge,policy,st);
        U winner = pop(&q,pos,k,mode,st);
        CHECK(winner == step.winner);
        hash = hash*UINT64_C(1000003) + winner;
    }
    CHECK(!q.size && !q.len && input == hops);
    Stamp c = stamp();
    free(q.tails);
    free(q.heap);
    free(q.pool);
    Stamp d = stamp();
    double factor = 1e9 / CLOCKS_PER_SEC;
    sink ^= hash;
    return (Sample){split((double)a.cpu*factor,(double)b.cpu*factor,
                          (double)c.cpu*factor,(double)d.cpu*factor),
                    split(0,wall(b,a),wall(c,a),wall(d,a)),hash};
}

static void record(const Trace *tr, U k, U hops, int p, int m) {
    Stats st = {0};
    Sample check = once(tr,k,hops,p,m,&st);
    CHECK(st.starts+st.links == hops && st.links == st.replacements);
    {
        size_t bytes = sizeof(Queue)+(tr->cap+1)*sizeof(Node)+tr->cap*sizeof(U);
        if (m == HEAD) bytes += k*k*sizeof(U);
        printf("check,%d,%d,%u,%zu,%d,%u,%u,%" PRIu64 ",%" PRIu64 ",%" PRIu64
               ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n",p,m,hops,bytes,
               m == HEAD ? 3 : 2,st.peak,st.heads,st.visits,st.starts,st.links,
               st.replacements,st.evictions,st.lookups,st.updates,check.digest);
    }
}

int main(int argc, char **argv) {
    CHECK(argc == 2 && (!strcmp(argv[1],"check") || !strcmp(argv[1],"time")));
    I header[3];
    fields(header,3);
    CHECK(header[0]>=1 && header[0]<=512 && header[1]>=1 && header[1]<=100000 &&
          header[2]>=1 && header[2]<=1000000);
    U k=(U)header[0], hops=(U)header[2];
    Trace traces[POLICIES];
    for (int p=0; p<POLICIES; ++p) traces[p]=read_trace(k,(U)header[1],hops);
    CHECK(getchar() == EOF);
    for (int i=0; i<9; ++i) record(&traces[i/3],k,hops,i/3,i%3);
    if (!strcmp(argv[1],"time")) {
        U reps = (250000U+hops-1)/hops;
        for (int round=-2; round<9; ++round) {
            for (int j=0; j<9; ++j) {
                int i=(j+round+9)%9, p=i/3, m=i%3;
                Split cpu={0}, elapsed={0};
                for (U r=0; r<reps; ++r) {
                    Sample x = once(&traces[p],k,hops,p,m,NULL);
                    cpu.setup+=x.cpu.setup; cpu.service+=x.cpu.service; cpu.total+=x.cpu.total;
                    elapsed.setup+=x.wall.setup; elapsed.service+=x.wall.service; elapsed.total+=x.wall.total;
                }
                printf("sample,%d,%d,%d,%u,%.0f,%.0f,%.0f,%.0f,%.0f,%.0f\n",p,m,round,
                       reps,cpu.setup,cpu.service,cpu.total,elapsed.setup,elapsed.service,elapsed.total);
            }
        }
    }
    for (int p=0; p<POLICIES; ++p) {
        free(traces[p].steps);
        free(traces[p].in);
    }
    return 0;
}
