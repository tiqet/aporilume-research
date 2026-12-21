module

public import Aporilume.CrossingHall
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

/-! Sections 1, 5: finite walks may repeat cells, backtrack and use diagonals. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset

def Steps (f : ℕ → ℕ) (n : ℕ) := ∀ i < n, f i ≤ f (i+1) + 1 ∧ f (i+1) ≤ f i + 1

/-- The subwalk between the last low visit before the first high visit. -/
theorem slab {f : ℕ → ℕ} {n a b l r : ℕ} (h : Steps f n) (hr : r ≤ n)
    (hlr : l ≤ r) (ha : f l ≤ a) (hb : b ≤ f r) (hab : a < b) :
    ∃ i j, l ≤ i ∧ i < j ∧ j ≤ r ∧ f i = a ∧ f j = b ∧
      ∀ k, i < k → k < j → a < f k ∧ f k < b := by
  let S := (Icc l r).filter fun k => b ≤ f k
  have ne : S.Nonempty := ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hlr, le_rfl⟩,hb⟩⟩
  let j := S.min' ne
  obtain ⟨jm,jb⟩ := mem_filter.mp (S.min'_mem ne)
  change b ≤ f j at jb
  obtain ⟨lj,jr⟩ : l ≤ j ∧ j ≤ r := mem_Icc.mp jm
  have below (k : ℕ) (hk : l ≤ k) (kj : k < j) : f k < b := by
    by_contra! hbad
    exact (not_le.mpr kj) (S.min'_le k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,by omega⟩,hbad⟩))
  let T := (Icc l j).filter fun k => f k ≤ a
  have nt : T.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,lj⟩,ha⟩⟩
  let i := T.max' nt
  obtain ⟨im,ia⟩ := mem_filter.mp (T.max'_mem nt)
  change f i ≤ a at ia
  obtain ⟨li,ij⟩ : l ≤ i ∧ i ≤ j := mem_Icc.mp im
  have lt : i < j := lt_of_le_of_ne ij (by intro eq; rw [eq] at ia; omega)
  have above (k : ℕ) (ik : i < k) (kj : k ≤ j) : a < f k := by
    by_contra! hbad
    exact (not_le.mpr ik) (T.le_max' k (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,kj⟩,hbad⟩))
  have hi := above (i+1) (by omega) lt
  have hj := below (j-1) (by omega) (by omega)
  have si := h i (by omega)
  have sj := h (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at sj
  exact ⟨i,j,li,lt,jr,by omega,by omega,fun k ik kj =>
    ⟨above k ik kj.le,below k (by omega) kj⟩⟩

theorem hits {f : ℕ → ℕ} {n l r : ℕ} (h : Steps f n) (hr : r ≤ n) (hl : l ≤ r)
    (x : ℕ) (a : f l ≤ x) (b : x ≤ f r) : ∃ k ∈ Icc l r, f k = x := by
  rcases a.eq_or_lt with e|e
  · exact ⟨l,mem_Icc.mpr ⟨le_rfl,hl⟩,e⟩
  obtain ⟨i,j,h1,h2,h3,_,eq,_⟩ := slab h hr hl le_rfl b e
  exact ⟨j,mem_Icc.mpr ⟨by omega,h3⟩,eq⟩

theorem interval_image {f : ℕ → ℕ} {n l r : ℕ} (h : Steps f n) (hr : r ≤ n) (hl : l ≤ r) :
    ∃ s t, s ≤ t ∧ (Icc l r).image f = Icc s t := by
  let A := (Icc l r).image f
  have ha : A.Nonempty := ⟨f l,mem_image.mpr ⟨l,mem_Icc.mpr ⟨le_rfl,hl⟩,rfl⟩⟩
  obtain ⟨i,im,ie⟩ := mem_image.mp (A.min'_mem ha)
  obtain ⟨j,jm,je⟩ := mem_image.mp (A.max'_mem ha)
  obtain ⟨li,ir⟩ := mem_Icc.mp im
  obtain ⟨lj,jr⟩ := mem_Icc.mp jm
  refine ⟨A.min' ha,A.max' ha,A.min'_le _ (A.max'_mem ha), Finset.Subset.antisymm
    (fun x hx => mem_Icc.mpr ⟨A.min'_le x hx,A.le_max' x hx⟩) ?_⟩
  intro x hx
  obtain ⟨ax,xb⟩ := mem_Icc.mp hx
  rw [← ie] at ax
  rw [← je] at xb
  rcases le_total i j with ij|ji
  · obtain ⟨k,km,ke⟩ := hits h (jr.trans hr) ij x ax xb
    rw [mem_Icc] at km
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,ke⟩
  · let g := fun k => r - k
    have rev : Steps (f ∘ g) r := by
      intro k hk
      have z := h (r-(k+1)) (by omega)
      rw [show r-(k+1)+1 = r-k by omega] at z
      exact ⟨z.2,z.1⟩
    obtain ⟨k,km,ke⟩ := hits (l:=r-i) (r:=r-j) rev (by omega) (by omega) x
      (by simpa [g,Nat.sub_sub_self ir] using ax) (by simpa [g,Nat.sub_sub_self jr] using xb)
    rw [mem_Icc] at km
    exact mem_image.mpr ⟨r-k,mem_Icc.mpr ⟨by omega,by omega⟩,ke⟩

variable {h w : ℕ}
abbrev Grid (h w : ℕ) := Finset (Fin h × Fin w)
structure Walk (X : Grid h w) where
  n : ℕ
  row : ℕ → Fin h
  col : ℕ → Fin w
  zero : ∀ i ≤ n, (row i,col i) ∈ X
  rs : Steps (fun i => (row i).val) n
  cs : Steps (fun i => (col i).val) n
  start : (col 0).val = 0
  finish : (col n).val + 1 = w

def Barrier (Y : Grid h w) := ∃ X : Grid h w, rows X = rows Y ∧ cols X = cols Y ∧ Nonempty (Walk X)
def Word (Y : Grid h w) := ∃ X : Grid h w, rows X = rows Y ∧ cols X = cols Y ∧
  ∃ p : Fin w → Fin h, (∀ j, (p j,j) ∈ X) ∧
    ∀ j k : Fin w, k.val = j.val + 1 → (p j).val ≤ (p k).val + 1 ∧ (p k).val ≤ (p j).val + 1

theorem word_barrier {Y : Grid h w} (hw : 0 < w) (a : Word Y) : Barrier Y := by
  obtain ⟨X,r,c,p,m,s⟩ := a
  let j := fun i : ℕ => (⟨min i (w-1),by omega⟩ : Fin w)
  refine ⟨X,r,c,⟨⟨w-1,p ∘ j,j,fun i _ => m (j i),?_,?_,?_,?_⟩⟩⟩
  · exact fun i hi => s (j i) (j (i+1)) (by simp only [j]; omega)
  · intro i hi; simp only [j]; omega
  · simp [j]
  · simp only [j]; omega

def Between (a x b : ℕ) := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

theorem middle {f : ℕ → ℕ} {n l r : ℕ} (h : Steps f n) (hr : r ≤ n) (hl : l ≤ r)
    (gap : ∃ x, Between (f l) x (f r)) :
    ∃ i j, l < i ∧ i ≤ j ∧ j < r ∧
      ∀ x, Between (f l) x (f r) ↔ ∃ k ∈ Icc i j, f k = x := by
  have forward (g : ℕ → ℕ) (hg : Steps g n) (wide : g l + 1 < g r) :
      ∃ i j, l < i ∧ i ≤ j ∧ j < r ∧
        ∀ x, g l < x ∧ x < g r ↔ ∃ k ∈ Icc i j, g k = x := by
    obtain ⟨s,t,ls,st,tr,es,et,m⟩ := slab hg hr hl le_rfl le_rfl (by omega : g l < g r)
    have wide' : s+1 < t := by
      have step := hg s (by omega)
      by_contra! hbad
      rw [show s+1=t by omega] at step
      omega
    refine ⟨s+1,t-1,by omega,by omega,by omega,fun x => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨k,km,ke⟩ := hits hg (tr.trans hr) st.le x (by omega) (by omega)
      rw [mem_Icc] at km
      have ks : k ≠ s := by intro e; rw [e] at ke; omega
      have kt : k ≠ t := by intro e; rw [e] at ke; omega
      exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,ke⟩
    · rintro ⟨k,km,rfl⟩
      rw [mem_Icc] at km
      exact m k (by omega) (by omega)
  obtain ⟨x,hx⟩ := gap
  unfold Between at *
  rcases hx with hx|hx
  · obtain ⟨i,j,a,b,c,d⟩ := forward f h (by omega)
    exact ⟨i,j,a,b,c,fun z => by rw [← d]; omega⟩
  · let g := fun k => f l - f k
    have gs : Steps g n := by
      intro k hk; have := h k hk; unfold g; omega
    obtain ⟨i,j,a,b,c,d⟩ := forward g gs (by unfold g; omega)
    refine ⟨i,j,a,b,c,fun z => ⟨?_,?_⟩⟩
    · intro hz
      obtain ⟨k,km,ke⟩ := (d (f l-z)).mp (by unfold g; omega)
      unfold g at ke
      exact ⟨k,km,by omega⟩
    · rintro ⟨k,km,rfl⟩
      have hmid := (d (g k)).mpr ⟨k,km,rfl⟩
      unfold g at hmid; omega

/-- No assumption of forward motion, or even a simple path. -/
theorem extract_interval {X : Grid h w} (P : Walk X) (L R : Fin w) (a b : Fin h)
    (lr : L < R) (gap : ∃ x, Between a.val x b.val)
    (left : ∀ i, (i,L) ∈ X → i = a) (right : ∀ i, (i,R) ∈ X → i = b) :
    ∃ s t, L.val < s ∧ s ≤ t ∧ t < R.val ∧
      (∀ j ∈ Icc s t, ∃ e ∈ X, e.2.val = j ∧ Between a.val e.1.val b.val) ∧
      ∀ i, Between a.val i b.val → ∃ e ∈ X, e.1.val = i ∧ e.2.val ∈ Icc s t := by
  have last := P.finish
  obtain ⟨l,r,_,lt,rn,el,er,inside⟩ := slab (a:=L.val) (b:=R.val) P.cs le_rfl
    (Nat.zero_le P.n) (by simp [P.start]) (by omega) lr
  have al := left (P.row l) (by rw [← Fin.ext el]; exact P.zero l (by omega))
  have br := right (P.row r) (by rw [← Fin.ext er]; exact P.zero r rn)
  obtain ⟨i,j,li,ij,jr,mid⟩ := middle P.rs rn lt.le (by simpa [al,br] using gap)
  simp only [al,br] at mid
  obtain ⟨s,t,st,im⟩ := interval_image P.cs (jr.le.trans rn) ij
  have atcol (y : ℕ) (hy : y ∈ Icc s t) :
      ∃ k ∈ Icc i j, (P.col k).val = y := mem_image.mp (im.symm ▸ hy)
  have bound (y : ℕ) (hy : y ∈ Icc s t) : L.val < y ∧ y < R.val := by
    obtain ⟨k,km,rfl⟩ := atcol y hy
    rw [mem_Icc] at km
    exact inside k (by omega) (by omega)
  refine ⟨s,t,(bound s (mem_Icc.mpr ⟨le_rfl,st⟩)).1,st,
    (bound t (mem_Icc.mpr ⟨st,le_rfl⟩)).2,?_,?_⟩
  · intro y hy
    obtain ⟨k,km,rfl⟩ := atcol y hy
    exact ⟨_,P.zero k (by have := mem_Icc.mp km; omega),rfl,(mid _).mpr ⟨k,km,rfl⟩⟩
  · intro y hy
    obtain ⟨k,km,rfl⟩ := (mid y).mp hy
    exact ⟨_,P.zero k (by have := mem_Icc.mp km; omega),rfl,by rw [← im]; exact mem_image_of_mem _ km⟩

#print axioms extract_interval
#print axioms word_barrier
#print axioms interval_image
end Aporilume.Crossing
