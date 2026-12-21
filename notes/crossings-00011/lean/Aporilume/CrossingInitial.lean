module

public import Aporilume.CrossingBridge

/-! Section 6.1, allocating blocks from the right. -/
@[expose] public section
namespace Aporilume.Crossing.Blocks
open Finset
variable {h w : ℕ}

def need (u T : ℕ) := max 1 (u-T)

theorem prefix_hit {f : ℕ → ℕ} (u : UnitStep f) (zero : f 0 = 0) (n k : ℕ)
    (ok : k ≤ f n) : ∃ m ≤ n, f m = k := by
  induction n with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases z : k ≤ f n
    · obtain ⟨m,l,e⟩ := ih z; exact ⟨m,by omega,e⟩
    · have := u n; exact ⟨n+1,le_rfl,by omega⟩

theorem prefix_bound {f : ℕ → ℕ} (u : UnitStep f) (zero : f 0 = 0)
    {T n m : ℕ} (short : n ≤ f n + T) (mn : m ≤ n) :
    f m ≤ m ∧ f m ≤ f n ∧ n-m ≤ f n-f m+T ∧ m ≤ f m+T := by
  have p := span u m (n-m)
  rw [Nat.add_sub_of_le mn] at p
  have q := span u 0 m
  rw [Nat.zero_add] at q; omega

/-- Allocate the last row, leaving either enough singletons or a saturated prefix. -/
theorem last_block {f : ℕ → ℕ} (u : UnitStep f) (zero : f 0 = 0)
    {T n U A B : ℕ} (short : n ≤ f n + T) (nz : 0 < U)
    (capacity : n ≤ A+U) (quota : n = A+U ∨ B + need U T ≤ f n) :
    ∃ m, m < n ∧ n-m ≤ U ∧ U ≤ T+(f n-f m) ∧ m ≤ A ∧ (m = A ∨ B ≤ f m) := by
  rcases quota with eq|q
  · have := prefix_bound u zero short (by omega : A ≤ n)
    exact ⟨A,by omega,by omega,by omega,le_rfl,.inl rfl⟩
  unfold need at q
  have p : ∃ k, k < n ∧ n-k ≤ U ∧ U ≤ T+(f n-f k) ∧ B ≤ f k := by
    by_cases heavy : T < U
    · obtain ⟨k,le,e⟩ := prefix_hit u zero n (f n - (U-T)) (Nat.sub_le _ _)
      have := prefix_bound u zero short le
      have ne : k ≠ n := by intro g; rw [g] at e; omega
      exact ⟨k,by omega,by omega,by omega,by omega⟩
    · have := prefix_bound u zero short (le_refl n)
      have step := u (n-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at step
      exact ⟨n-1,by omega,by omega,by omega,by omega⟩
  obtain ⟨k,lt,cap,met,rem⟩ := p
  rcases le_total k A with e|e
  · exact ⟨k,lt,cap,met,e,.inr rem⟩
  · have le := span u A (k-A)
    rw [Nat.add_sub_of_le e] at le
    exact ⟨A,by omega,by omega,by omega,le_rfl,.inl rfl⟩

theorem allocate (f : ℕ → ℕ) (u : UnitStep f) (zero : f 0 = 0)
    (U : Lengths h) (T : ℕ) (J : Finset (Fin h)) (n : ℕ)
    (pos : ∀ i ∈ J, 0 < U i) (short : n ≤ f n + T)
    (capacity : n ≤ ∑ i ∈ J, U i)
    (quota : n = ∑ i ∈ J, U i ∨ (∑ i ∈ J, need (U i) T) ≤ f n) :
    ∃ b : Lengths h, (∑ i, b i) = n ∧ (∀ i, 0 < b i ↔ i ∈ J) ∧
      (∀ i, b i ≤ U i) ∧ ∀ i ∈ J, U i ≤ T + used f b i := by
  induction J using Finset.strongInductionOn generalizing n with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with e|ne
    · subst J; simp at capacity; exact ⟨fun _ => 0,by simp [capacity]⟩
    let j := J.max' ne
    have jm : j ∈ J := J.max'_mem ne
    rw [← sum_erase_add J U jm] at capacity quota
    rw [← sum_erase_add J (fun i => need (U i) T) jm] at quota
    obtain ⟨m,lt,sz,paid,c,q⟩ := last_block u zero short (pos j jm) capacity quota
    obtain ⟨b,t,s,d,p⟩ := ih (J.erase j) (erase_ssubset jm) m
      (fun i hi => pos i (mem_of_mem_erase hi)) (prefix_bound u zero short lt.le).2.2.2 c q
    have bj : b j = 0 := by have := s j; simp at this; omega
    let r : Lengths h := fun i => b i + if i = j then n-m else 0
    have endAt : start r j = m := by
      rw [← t]; apply sum_congr rfl; intro i _
      by_cases e : i < j
      · simp [e,r,e.ne]
      · have no : b i = 0 := by
          by_contra! hpos
          obtain ⟨diff,mem⟩ := mem_erase.mp ((s i).mp (by omega))
          exact e (lt_of_le_of_ne (J.le_max' i mem) diff)
        simp [e,no]
    refine ⟨r,?_,?_,?_,?_⟩
    · unfold r; rw [sum_add_distrib,t]; simp; omega
    · intro i; by_cases eq : i = j
      · subst i; simp [r,jm]; omega
      · simpa [r,eq] using s i
    · intro i; by_cases eq : i = j
      · subst i; simpa [r,bj] using sz
      · simpa [r,eq] using d i
    · intro i im; by_cases eq : i = j
      · subst i; unfold used; rw [endAt]; simp only [r,bj,ite_true,zero_add,Nat.add_sub_of_le lt.le]; exact paid
      · have st : start r i = start b i := by
          apply sum_congr rfl; intro k _
          by_cases ki : k < i
          · have kj := (ki.trans_le (show i ≤ j from J.le_max' i im)).ne
            simp [r,kj]
          · simp [ki]
        unfold used; rw [st,show r i = b i by simp [r,eq]]
        exact p i (mem_erase.mpr ⟨eq,im⟩)

structure Region (D : Data h) (J : Finset (Fin h)) : Prop where
  pos : ∀ i ∈ J, 0 < D.u i
  convex : ∀ i j k, i < j → j < k → i ∈ J → k ∈ J → j ∈ J
  mass : D.w ≤ ∑ i ∈ J, D.u i
  heavy : ∀ i, D.d+D.t < D.u i → i ∈ J

variable {D : Data h} {J : Finset (Fin h)}

theorem trimmed (R : Region D J) : ∃ K, Region D K ∧
    ∀ i ∈ K, ((∀ j ∈ K, i ≤ j) ∨ ∀ j ∈ K, j ≤ i) →
      D.u i ≤ D.d+D.t → (∑ j ∈ K.erase i, D.u j) < D.w := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases ok : ∀ i ∈ J, ((∀ j ∈ J, i ≤ j) ∨ ∀ j ∈ J, j ≤ i) →
        D.u i ≤ D.d+D.t → (∑ j ∈ J.erase i, D.u j) < D.w
    · exact ⟨_,R,ok⟩
    push Not at ok
    obtain ⟨i,m,e,low,t⟩ := ok
    refine ih _ (erase_ssubset m) ⟨fun j hj => R.pos _ (mem_of_mem_erase hj),?_,t,?_⟩
    · intro a j b aj jb ha hb
      have u := mem_of_mem_erase ha; have v := mem_of_mem_erase hb
      refine mem_erase.mpr ⟨?_,R.convex a j b aj jb u v⟩
      rcases e with l|r
      · have := l a u; omega
      · have := r b v; omega
    · exact fun j p => mem_erase.mpr ⟨by intro eq; subst j; omega,R.heavy j p⟩

def req (D : Data h) (i : Fin h) := need (D.u i) (D.d+D.t)

theorem sum_charge (R : Region D J) (H : Finset (Fin h)) (sub : H ⊆ J)
    (heavy : ∀ i ∈ H, D.d+D.t < D.u i) :
    (∑ i ∈ J, req D i) + H.card*(D.d+D.t) ≤ ∑ i ∈ J, D.u i := by
  have eq : H.card*(D.d+D.t) = ∑ i ∈ J, if i ∈ H then D.d+D.t else 0 := by
    rw [← sum_filter,show J.filter (fun i => i ∈ H) = H by ext; simp; exact fun h => sub h]
    simp
  rw [eq,← sum_add_distrib]
  apply sum_le_sum; intro i m
  have := R.pos i m
  unfold req need; split
  · rename_i hi; have := heavy i hi; omega
  · omega

theorem region_quota (R : Region D J) (nh : Nonhard D) (hw : 0 < D.w)
    (minimal : ∀ i ∈ J, ((∀ j ∈ J, i ≤ j) ∨ ∀ j ∈ J, j ≤ i) →
      D.u i ≤ D.d+D.t → (∑ j ∈ J.erase i, D.u j) < D.w) :
    (∑ i ∈ J, req D i) ≤ D.w ∧
    ((∀ i, D.u i ≤ D.d+D.t) ∨ (∑ i ∈ J, req D i) + (D.d+D.t) ≤ D.w) := by
  have ne : J.Nonempty := by
    have := R.mass; by_contra! e; simp [e] at this; omega
  let a := J.min' ne
  let b := J.max' ne
  have am : a ∈ J := J.min'_mem ne
  have bm : b ∈ J := J.max'_mem ne
  have left : ∀ j ∈ J, a ≤ j := fun j m => J.min'_le j m
  have right : ∀ j ∈ J, j ≤ b := fun j m => J.le_max' j m
  by_cases ends : D.d+D.t < D.u a ∧ D.d+D.t < D.u b
  · suffices (∑ i ∈ J, req D i) + (D.d+D.t) ≤ D.w from ⟨by omega,.inr this⟩
    by_cases ab : a = b
    · have eq : J = {a} := by
        ext i; rw [mem_singleton]; exact ⟨fun m => by have := left i m; have := right i m; omega,
          fun e => e.symm ▸ am⟩
      rw [eq,sum_singleton]; have := D.bound a; unfold req need; omega
    by_cases no : ∀ i, i ≠ a → i ≠ b → D.u i ≤ D.d+D.t
    · have cut := nh a b ab ends.1 ends.2 no
      let K := (J.erase a).erase b
      have sub : K ⊆ univ.filter (fun i => min a b < i ∧ i < max a b) := by
        intro i m
        obtain ⟨ib,ia,im⟩ := show i ≠ b ∧ i ≠ a ∧ i ∈ J by simpa [K] using m
        have := left i im; have := right i im
        simp only [mem_filter,mem_univ,true_and,min_lt_iff,lt_max_iff]; omega
      have eq : ∑ i ∈ K, req D i = K.card := by
        have unit (i) (m : i ∈ K) : req D i = 1 := by
          have := no i (mem_erase.mp (mem_erase.mp m).2).1 (mem_erase.mp m).1
          unfold req need; omega
        rw [sum_congr rfl unit]; simp
      have ca := card_le_card sub
      rw [← sum_erase_add J (req D) am,← sum_erase_add _ (req D) (mem_erase.mpr ⟨Ne.symm ab,bm⟩ : b ∈ J.erase a),eq]
      unfold req need; omega
    · push Not at no
      obtain ⟨i,ia,ib,m⟩ := no
      have sub : ({i,a,b} : Finset _) ⊆ J := by
        intro k e; simp at e; rcases e with rfl|rfl|rfl <;> first | assumption | exact R.heavy _ m
      have ch := sum_charge R _ sub (by simp [m,ends])
      have tot := (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => Nat.zero_le (D.u i))).trans_eq D.total
      simp [ia,ib,ab] at ch; omega
  · obtain ⟨i,m,e,low⟩ : ∃ i ∈ J, ((∀ j ∈ J, i ≤ j) ∨ ∀ j ∈ J, j ≤ i) ∧ D.u i ≤ D.d+D.t := by
      by_cases l : D.u a ≤ D.d+D.t
      · exact ⟨a,am,.inl left,l⟩
      · exact ⟨b,bm,.inr right,by omega⟩
    have tiny := minimal i m e low
    have one : req D i = 1 := by unfold req need; omega
    rw [← sum_erase_add J (req D) m,one]
    by_cases all : ∀ j, D.u j ≤ D.d+D.t
    · have s : ∑ j ∈ J.erase i, req D j ≤ ∑ j ∈ J.erase i, D.u j := by
        apply sum_le_sum; intro j hj; have := R.pos _ (mem_of_mem_erase hj); unfold req need; omega
      exact ⟨by omega,.inl all⟩
    · push Not at all
      obtain ⟨j,hj⟩ := all
      have bound : ∑ k ∈ J.erase i, (req D k + (if k = j then D.d+D.t else 0)) ≤ ∑ k ∈ J.erase i, D.u k := by
        apply sum_le_sum; intro k mk; have := R.pos _ (mem_of_mem_erase mk)
        unfold req need; split <;> subst_vars <;> omega
      rw [sum_add_distrib,sum_ite_eq'] at bound
      have ji : j ∈ J.erase i := mem_erase.mpr ⟨by intro eq; subst j; omega,R.heavy j hj⟩
      simp only [ji,ite_true] at bound
      exact ⟨by omega,.inr (by omega)⟩

theorem initial (R : Region D J) (nh : Nonhard D) (hw : 0 < D.w)
    (zero : D.S 0 = 0) (total : D.S D.w + (D.d + D.t) = D.w) : ∃ b, Legal D b := by
  obtain ⟨K,H,minimal⟩ := trimmed R
  obtain ⟨cnt,all|q⟩ := region_quota H nh hw minimal
  · have eq (i : Fin h) : need (D.u i) D.w = req D i := by
      have := D.bound i; have := all i; unfold req need; omega
    obtain ⟨b,t,s,c,_⟩ := allocate id (by intro n; simp) rfl D.u D.w K D.w H.pos
      (by simp) H.mass (.inr (by simp_rw [eq]; exact cnt))
    exact ⟨b,t,fun i j k l r a z => (s j).mpr (H.convex _ _ _ l r ((s i).mp a) ((s k).mp z)),
      c,fun i => (all i).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨b,t,s,c,p⟩ := allocate D.S D.su zero D.u (D.d+D.t) K D.w H.pos
      (by omega) H.mass (.inr (by change (∑ i ∈ K, req D i) ≤ _; omega))
    refine ⟨b,t,fun i j k l r a z => (s j).mpr (H.convex _ _ _ l r ((s i).mp a) ((s k).mp z)),c,?_⟩
    intro i; by_cases m : i ∈ K
    · exact p i m
    · have low := le_of_not_gt (fun z => m (H.heavy i z)); omega

#print axioms initial
#print axioms region_quota
#print axioms allocate
end Aporilume.Crossing.Blocks
