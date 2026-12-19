module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Controlled extrapolation of separately affine scores.
The existence of representations, determinant identities and leaf bounds
are external hypotheses. Coordinates are arbitrary real finite arrays. -/
open Finset
public section
namespace Aporilume.Polar
variable {ι κ : Type}

/-- The constant term is the only loss in replacing one input by a linear
combination whose coefficients need not sum to one. -/
theorem affine_step (S : Finset ι) (D : Finset κ) (w : ι → ℝ) (x : ι → κ → ℝ)
    (target a : κ → ℝ) (b : ℝ)
    (rep : ∀ j ∈ D, target j = ∑ i ∈ S, w i * x i j) :
    b + (∑ j ∈ D, a j * target j) =
      (∑ i ∈ S, w i * (b + ∑ j ∈ D, a j * x i j)) + (1 - ∑ i ∈ S, w i) * b := by
  have h : (∑ j ∈ D, a j * target j) = ∑ i ∈ S, w i * ∑ j ∈ D, a j * x i j := by
    simp_rw [mul_sum]
    rw [sum_comm (s := S) (t := D)]
    refine sum_congr rfl fun j hj => ?_
    rw [rep j hj, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  ring

/-- A marginal that is nearly constant controls the normalization loss. -/
theorem mass_error (S : Finset ι) (w f : ι → ℝ) (q x ε d : ℝ)
    (hq : 0 < q) (he : 0 ≤ ε) (hw : ∑ i ∈ S, |w i| ≤ d)
    (rep : x = ∑ i ∈ S, w i * f i) (hx : |x-q| ≤ ε)
    (hf : ∀ i ∈ S, |f i-q| ≤ ε) :
    |1 - ∑ i ∈ S, w i| ≤ (d+1)*ε/q := by
  have h : |∑ i ∈ S, w i * (f i-q)| ≤ d*ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hw he)
    rw [sum_mul]
    exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)
  have ident : (1 - ∑ i ∈ S, w i)*q = (∑ i ∈ S, w i*(f i-q)) - (x-q) := by
    rw [rep]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  apply (le_div_iff₀ hq).mpr
  rw [← abs_of_pos hq, ← abs_mul, ident]
  have tri := abs_sub_le (∑ i ∈ S, w i * (f i-q)) 0 (x-q)
  rw [sub_zero, zero_sub, abs_neg] at tri
  linarith

/-- Bound after h successive substitutions. Set the score to zero on
unreachable lists (and their descendants). Leaves may have signed scores. -/
theorem extrapolate (h : ℕ) (d ε G : ℝ) (hd : 0 ≤ d) (he : 0 ≤ ε) (hg : 0 ≤ G)
    (S : ℕ → Finset ι) (w : ℕ → ι → ℝ) (v : List ι → ℝ)
    (hw : ∀ j < h, ∑ i ∈ S j, |w j i| ≤ d)
    (step : ∀ j < h, ∀ xs : List ι, xs.length = j →
       |v xs - ∑ i ∈ S j, w j i * v (i :: xs)| ≤ ε)
    (leaf : ∀ xs : List ι, xs.length = h → |v xs| ≤ G) :
    |v []| ≤ d^h * G + (∑ j ∈ range h, d^j)*ε := by
  have bound (l : ℕ) (xs : List ι) (eq : xs.length + l = h) :
      |v xs| ≤ d^l * G + (∑ j ∈ range l, d^j)*ε := by
    induction l generalizing xs with
    | zero => simpa using leaf xs (by omega)
    | succ l ih =>
      let j := xs.length
      have hj : j < h := by omega
      let B := d^l * G + (∑ j ∈ range l, d^j)*ε
      have hb : 0 ≤ B := by unfold B; positivity
      have aux : |∑ i ∈ S j, w j i * v (i :: xs)| ≤ d*B := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        apply le_trans _ (mul_le_mul_of_nonneg_right (hw j hj) hb)
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih (i :: xs) (by simp; omega)) (abs_nonneg _)
      have tri := abs_sub_le (v xs) (∑ i ∈ S j, w j i * v (i :: xs)) 0
      rw [sub_zero, sub_zero] at tri
      apply le_trans (tri.trans (add_le_add (step j hj xs rfl) aux))
      unfold B
      rw [sum_range_succ', pow_zero, pow_succ]
      simp_rw [pow_succ', ← mul_sum]
      exact le_of_eq (by ring)
  exact bound h [] (by simp)

#print axioms affine_step
#print axioms mass_error
#print axioms extrapolate
end Aporilume.Polar
