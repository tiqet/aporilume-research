module

public import Aporilume.CrossingHard

/-! Statement directly on the two explicit lists of zero counts.
For inconsistent inputs both existential predicates are false. -/
@[expose] public section
namespace Aporilume.Crossing
open Blocks Finset
variable {h w : ℕ}

def HasBarrier (u : Fin h → ℕ) (v : Fin w → ℕ) :=
  ∃ X : Grid h w, rows X = u ∧ cols X = v ∧ Nonempty (Walk X)

def OneCell (u : Fin h → ℕ) (v : Fin w → ℕ) :=
  ∃ X : Grid h w, rows X = u ∧ cols X = v ∧
    ∃ p : Fin w → Fin h, (∀ j, (p j,j) ∈ X) ∧
      ∀ j k : Fin w, k.val = j.val + 1 → (p j).val ≤ (p k).val + 1 ∧ (p k).val ≤ (p j).val + 1

theorem normalization_margins (u : Fin h → ℕ) (v : Fin w → ℕ) (hw : 0 < w)
    (bound : ∀ j, v j ≤ 3) : HasBarrier u v ↔ OneCell u v := by
  constructor
  · rintro ⟨X,r,c,m⟩
    rw [← r,← c]
    exact (normalization X hw (by rw [c]; exact bound)).mp ⟨X,rfl,rfl,m⟩
  · rintro ⟨X,r,c,m⟩
    rw [← r,← c]
    exact word_barrier (Y:=X) hw ⟨X,rfl,rfl,m⟩

/-- The order-independent predicate from §8, on consistent margins. -/
def TwoTest (u : Fin h → ℕ) (v : Fin w → ℕ) :=
  (∀ j, 1 ≤ v j) ∧ ∃ J : Finset (Fin h), (∀ i ∈ J, 0 < u i) ∧
    (∀ i j k, i < j → j < k → i ∈ J → k ∈ J → j ∈ J) ∧
    w ≤ ∑ i ∈ J, u i ∧ ∀ i, (∑ j, if v j = 2 then 1 else 0) < u i → i ∈ J

theorem two_test (Y : Grid h w) (hw : 0 < w) (two : ∀ j, cols Y j ≤ 2) :
    Barrier Y ↔ TwoTest (rows Y) (cols Y) := by
  by_cases pos : ∀ j, 1 ≤ cols Y j
  · have A : Small Y := fun j => ⟨pos j,(two j).trans (by decide)⟩
    have t : number Y 3 = 0 := sum_eq_zero fun j _ => by have := two j; split <;> omega
    rw [two_characterization A hw two]
    constructor
    · rintro ⟨J,R⟩
      refine ⟨pos,J,R.pos,R.convex,R.mass,?_⟩
      intro i m; apply R.heavy; simp only [dataOf,t,Nat.add_zero]; exact m
    · rintro ⟨_,J,p,c,m,r⟩
      refine ⟨J,p,c,m,?_⟩
      simp only [dataOf,t,Nat.add_zero]; exact r
  · refine ⟨?_,fun t => (pos t.1).elim⟩
    rintro ⟨X,_,c,⟨P⟩⟩
    apply False.elim; apply pos; intro j
    obtain ⟨i,m⟩ := visits P j
    rw [← c]; exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨m,rfl⟩⟩

theorem order_invariant (X Y : Grid h w) (hw : 0 < w) (two : ∀ j, cols X j ≤ 2)
    (r : rows X = rows Y) (e : Fin w ≃ Fin w) (c : ∀ j, cols Y j = cols X (e j)) :
    Barrier X ↔ Barrier Y := by
  have t : ∀ j, cols Y j ≤ 2 := fun j => (c j).le.trans (two _)
  rw [two_test X hw two,two_test Y hw t,r]
  have sum : (∑ j, if cols Y j = 2 then 1 else 0) = ∑ j, if cols X j = 2 then 1 else 0 := by
    simp_rw [c]; exact Equiv.sum_comp e (fun j => if cols X j = 2 then 1 else 0)
  have pos : (∀ j, 1 ≤ cols X j) ↔ ∀ j, 1 ≤ cols Y j := by
    simp_rw [c]; exact e.surjective.forall
  unfold TwoTest; rw [sum,pos]

#print axioms normalization_margins
#print axioms two_test
#print axioms order_invariant
end Aporilume.Crossing
