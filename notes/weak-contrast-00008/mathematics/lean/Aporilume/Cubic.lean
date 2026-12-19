module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite dual form of the cubic obstruction. Triangle weights and the
pair-supported correction are inputs, not a matrix Taylor expansion. -/
open Finset
public section
noncomputable section
namespace Aporilume.Cubic

variable {α : Type} [DecidableEq α]

/-- Sum the test vector over all rows containing a given face. -/
def marginal (rows : Finset (Finset α)) (u : Finset α → ℝ) (T : Finset α) : ℝ :=
  ∑ I ∈ rows with T ⊆ I, u I

/-- Transpose the inclusion matrix of `d`-faces against a test vector. -/
theorem inclusion_pairing (S : Finset α) (k d : ℕ) (u w : Finset α → ℝ) :
    (∑ I ∈ S.powersetCard k, u I * ∑ T ∈ I.powersetCard d, w T) =
      ∑ T ∈ S.powersetCard d, w T * marginal (S.powersetCard k) u T := by
  have faces (I : Finset α) (hi : I ∈ S.powersetCard k) :
      I.powersetCard d = (S.powersetCard d).filter (· ⊆ I) := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hi).1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  calc
    _ = ∑ I ∈ S.powersetCard k, ∑ T ∈ S.powersetCard d,
        if T ⊆ I then w T * u I else 0 := by
      refine sum_congr rfl fun I hi => ?_
      rw [faces I hi, ← sum_filter, mul_comm, sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [marginal, mul_sum, sum_filter]

/-- Every test vector orthogonal to the pair columns sees only triangles.
The scalar `c` may in particular be the cubic prefactor `6 * ε^3`. -/
theorem triangle_pairing (S : Finset α) (k : ℕ) (u p t : Finset α → ℝ) (c : ℝ)
    (hu : ∀ P ∈ S.powersetCard 2, marginal (S.powersetCard k) u P = 0) :
    (∑ I ∈ S.powersetCard k, u I * ((∑ P ∈ I.powersetCard 2, p P) +
      c * ∑ T ∈ I.powersetCard 3, t T)) =
      c * ∑ T ∈ S.powersetCard 3, t T * marginal (S.powersetCard k) u T := by
  simp only [mul_add, mul_left_comm (u _) c, sum_add_distrib, ← mul_sum]
  rw [inclusion_pairing S k 2, inclusion_pairing S k 3,
    sum_eq_zero (fun P hP => by rw [hu P hP, mul_zero]), zero_add]

/-- Squared Euclidean bound for a centered vector with a one-sided cap.
Apply to scores minus their mean, with `M` the maximum minus the mean. -/
theorem centered_sq_bound {β : Type} (R : Finset β) (x : β → ℝ) (M : ℝ)
    (center : ∑ i ∈ R, x i = 0) (cap : ∀ i ∈ R, x i ≤ M) :
    (∑ i ∈ R, x i ^ 2) ≤ (R.card : ℝ) * (R.card - (1 : ℝ)) * M ^ 2 := by
  have total : (∑ i ∈ R, (M - x i)) = R.card * M := by
    rw [sum_sub_distrib, center, sub_zero, sum_const, nsmul_eq_mul]
  have step (i : β) (hi : i ∈ R) :
      x i ^ 2 ≤ M * (R.card * M - M) + (2 * M - R.card * M) * x i := by
    have bound : M - x i ≤ R.card * M := total ▸
      single_le_sum (f := fun j => M - x j) (fun j hj => sub_nonneg.mpr (cap j hj)) hi
    linarith only [mul_nonneg (sub_nonneg.mpr (cap i hi)) (sub_nonneg.mpr bound)]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, center]
  exact le_of_eq (by ring)

#print axioms inclusion_pairing
#print axioms triangle_pairing
#print axioms centered_sq_bound
end Aporilume.Cubic
