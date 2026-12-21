module

public import Aporilume.CrossingGeometry
public import Aporilume.CrossingArithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Simultaneous version of the marker deletion in §5. A marker deletes
only labels of its own endpoint color on that side within its budget. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset

abbrev Mark := ℕ × ℕ

def Consecutive (S : Finset ℕ) (x y : ℕ) :=
  x ∈ S ∧ y ∈ S ∧ x < y ∧ ∀ z ∈ S, x < z → z < y → False

def switches (S : Finset ℕ) (c : ℕ → Bool) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ (S ∩ Ioo p.1 p.2) = ∅ ∧ c p.1 ≠ c p.2

theorem switch_iff {S : Finset ℕ} {c : ℕ → Bool} {x y : ℕ} :
    (x,y) ∈ switches S c ↔ Consecutive S x y ∧ c x ≠ c y := by
  simp only [switches,mem_filter,mem_product,Consecutive]
  constructor
  · rintro ⟨⟨a,b⟩,l,e,d⟩
    exact ⟨⟨a,b,l,fun z hz xz zy => notMem_empty z (e ▸ (show z ∈ S ∩ Ioo x y from
      mem_inter.mpr ⟨hz,mem_Ioo.mpr ⟨xz,zy⟩⟩))⟩,d⟩
  · rintro ⟨⟨a,b,l,e⟩,d⟩
    refine ⟨⟨a,b⟩,l,eq_empty_of_forall_notMem fun z hz => ?_,d⟩
    obtain ⟨s,t⟩ := mem_inter.mp hz
    exact e z s (mem_Ioo.mp t).1 (mem_Ioo.mp t).2

/-- Even across many erased runs one original switch has the surviving orientation. -/
theorem original_switch {S : Finset ℕ} {c : ℕ → Bool} {x y : ℕ}
    (a : x ∈ S) (b : y ∈ S) (l : x < y) (d : c x ≠ c y) :
    ∃ i j, (i,j) ∈ switches S c ∧ x ≤ i ∧ j ≤ y ∧ c i = c x ∧ c j = c y := by
  let B := S.filter fun z => x ≤ z ∧ c z = c y
  have ne : B.Nonempty := ⟨y,mem_filter.mpr ⟨b,l.le,rfl⟩⟩
  let j := B.min' ne
  have jy : j ≤ y := B.min'_le _ (mem_filter.mpr ⟨b,l.le,rfl⟩)
  obtain ⟨sj,xj,cj⟩ : j ∈ S ∧ x ≤ j ∧ c j = c y := mem_filter.mp (B.min'_mem ne)
  have lt : x < j := lt_of_le_of_ne xj (fun e => d ((congrArg c e).trans cj))
  let A := S.filter fun z => z < j
  have na : A.Nonempty := ⟨x,mem_filter.mpr ⟨a,lt⟩⟩
  let i := A.max' na
  have xi : x ≤ i := A.le_max' x (mem_filter.mpr ⟨a,lt⟩)
  obtain ⟨si,ij⟩ : i ∈ S ∧ i < j := mem_filter.mp (A.max'_mem na)
  have diff : c i ≠ c y := fun e => (not_le.mpr ij)
    (B.min'_le i (mem_filter.mpr ⟨si,xi,e⟩))
  have same : c i = c x := by cases h : c y <;> simp [h] at diff d <;> simp [diff,d]
  refine ⟨i,j,switch_iff.mpr ⟨⟨si,sj,ij,?_⟩,by rw [cj]; exact diff⟩,xi,jy,same,cj⟩
  exact fun z sz iz zj => (not_le.mpr iz) (A.le_max' z (mem_filter.mpr ⟨sz,zj⟩))

def charge (c : ℕ → Bool) (b : Mark → Bool → ℕ) (p : Mark) (v : Bool) : Finset ℕ :=
  if c p.1 = v then Ioc (p.1 + 1 - b p v) (p.1 + 1) |>.image Nat.pred
  else Ico p.2 (p.2 + b p v)

def kept (S : Finset ℕ) (c : ℕ → Bool) (b : Mark → Bool → ℕ) :=
  S.filter fun x => x ∉ (switches S c).biUnion (fun p => charge c b p (c x))

theorem quota (S : Finset ℕ) (c : ℕ → Bool) (b : Mark → Bool → ℕ) (v : Bool) :
    (S.filter fun x => c x = v).card ≤ ((kept S c b).filter fun x => c x = v).card +
      ∑ p ∈ switches S c, b p v := by
  let U := (switches S c).biUnion fun p => charge c b p v
  have hU : U.card ≤ ∑ p ∈ switches S c, b p v := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p _
    unfold charge
    split
    · apply card_image_le.trans; rw [Nat.card_Ioc]; omega
    · rw [Nat.card_Ico]; omega
  refine le_trans (card_le_card (t := ((kept S c b).filter fun x => c x = v) ∪ U) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left hU _))
  intro x hx
  obtain ⟨sx,eq⟩ := mem_filter.mp hx
  by_cases hu : x ∈ U
  · exact mem_union_right _ hu
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sx,by rw [eq]; exact hu⟩,eq⟩)

theorem extend_gap (S : Finset ℕ) (c : ℕ → Bool) (b : Mark → Bool → ℕ) (g : ℕ)
    (fund : ∀ i j, (i,j) ∈ switches S c → g + i + 1 ≤ j + b (i,j) (c i) + b (i,j) (c j))
    {x y : ℕ} (a : x ∈ kept S c b) (z : y ∈ kept S c b) (l : x < y) (d : c x ≠ c y) :
    x + 1 + g ≤ y ∧ ∃ i j, (i,j) ∈ switches S c ∧ x ≤ i ∧ j ≤ y ∧ c i = c x ∧ c j = c y := by
  obtain ⟨ax,hx⟩ := mem_filter.mp a
  obtain ⟨zy,hy⟩ := mem_filter.mp z
  obtain ⟨i,j,m,xi,jy,ci,cj⟩ := original_switch ax zy l d
  refine ⟨?_,i,j,m,xi,jy,ci,cj⟩
  have L : x + b (i,j) (c x) ≤ i := by
    by_contra! h
    apply hx; refine mem_biUnion.mpr ⟨(i,j),m,?_⟩
    simp only [charge,ci,ite_true]
    exact mem_image.mpr ⟨x+1,mem_Ioc.mpr ⟨by omega,by omega⟩,rfl⟩
  have R : j + b (i,j) (c y) ≤ y := by
    by_contra! h
    apply hy; refine mem_biUnion.mpr ⟨(i,j),m,?_⟩
    simpa only [charge,ci,ite_eq_right d,mem_Ico] using And.intro jy h
  have := fund i j m
  rw [ci,cj] at this
  omega

theorem fewer_switches {S T : Finset ℕ} (c : ℕ → Bool) (sub : T ⊆ S) :
    (switches T c).card ≤ (switches S c).card := by
  have ex (p : Mark) (hp : p ∈ switches T c) :
      ∃ q ∈ switches S c, p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    obtain ⟨⟨a,b,l,_⟩,d⟩ := switch_iff.mp hp
    obtain ⟨i,j,m,u,v,_⟩ := original_switch (sub a) (sub b) l d
    exact ⟨(i,j),m,u,v⟩
  choose! f hf h using ex
  refine card_le_card_of_injOn f (fun p hp => hf p hp) ?_
  intro p hp q hq eq
  change p ∈ switches T c at hp
  change q ∈ switches T c at hq
  change f p = f q at eq
  have a := h p hp
  have b := h q hq
  rw [← eq] at b
  have lt := (switch_iff.mp (hf p hp)).1.2.2.1
  obtain ⟨pl,pr,_,pn⟩ := (switch_iff.mp hp).1
  obtain ⟨ql,qr,_,qn⟩ := (switch_iff.mp hq).1
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with hlt|e|hgt
    · exact (pn _ ql hlt (by omega)).elim
    · exact e
    · exact (qn _ pl hgt (by omega)).elim
  · rcases lt_trichotomy p.2 q.2 with hlt|e|hgt
    · exact (qn _ pr (by omega) hlt).elim
    · exact e
    · exact (pn _ qr (by omega) hgt).elim

/-- Half-open original interval [s,t) inside extended gap [l,r).
The chosen subwindow is paid solely from the old deficit. -/
theorem paid_window (l r s t g eps : ℕ) (cost : ℕ → ℕ)
    (ls : l ≤ s) (tr : t ≤ r) (room : l+g ≤ r)
    (unitCost : ∀ i, cost i ≤ 1) (paid : ∑ i ∈ Ico s t, cost i ≤ eps)
    (coverage : g + ∑ i ∈ Ico s t, cost i ≤ t-s+eps) :
    ∃ a, l ≤ a ∧ a+g ≤ r ∧ ∑ i ∈ Ico a (a+g), cost i ≤ eps := by
  by_cases long : s+g ≤ t
  · refine ⟨s,ls,by omega,le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) paid⟩
    exact fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,lt_of_lt_of_le (mem_Ico.mp hi).2 long⟩
  let a := min s (r-g)
  have al : l ≤ a := by unfold a; omega
  have ar : a+g ≤ r := by unfold a; omega
  have sub : Ico s t ⊆ Ico a (a+g) := by
    intro i hi; rw [mem_Ico] at hi ⊢; unfold a; omega
  have total := sum_sdiff (f:=cost) sub
  have diff : ∑ i ∈ Ico a (a+g) \ Ico s t, cost i ≤ (Ico a (a+g) \ Ico s t).card := by
    simpa using (sum_le_sum (s:=Ico a (a+g) \ Ico s t) fun i _ => unitCost i)
  rw [card_sdiff_of_subset sub,Nat.card_Ico,Nat.card_Ico] at diff
  exact ⟨a,al,ar,by omega⟩

#print axioms paid_window
#print axioms fewer_switches
#print axioms quota
#print axioms extend_gap
end Aporilume.Crossing
