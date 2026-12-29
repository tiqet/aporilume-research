module

public import Aporilume.SeqPAV.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prefix induction, using the last half of the same legal path. -/

open Finset
public section
noncomputable section
namespace Aporilume.SeqPAV

/-- In units of `1/(12a)` the successive allowances are 12, 6, 4 and 3.
The nested cutoffs automatically include a partially used last run. -/
private def budget (a r : ℕ) := 3*r + 6*min r a + 2*min r (2*a) + min r (3*a)

private theorem charge (a d : ℕ) (ha : 0 < a) :
    12 * (a : ℝ) * (1 / ((a : ℝ) + d)) ≤ (budget a (d+1) : ℝ) - budget a d := by
  have step (k : ℕ) (hk : budget a d + k ≤ budget a (d+1)) (h : 12*a ≤ k*(a+d)) :
      12 * (a : ℝ) * (1 / ((a : ℝ) + d)) ≤ (budget a (d+1) : ℝ) - budget a d := by
    apply le_trans (b := (k : ℝ))
    · rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (a : ℝ) + d)]
      exact_mod_cast h
    · rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hk
  unfold budget at step ⊢
  by_cases h₁ : d < a
  · exact step 12 (by omega) (by omega)
  by_cases h₂ : d < 2*a
  · exact step 6 (by omega) (by omega)
  by_cases h₃ : d < 3*a
  · exact step 4 (by omega) (by omega)
  exact step 3 (by omega) (by omega)

theorem harmonic_bound (a r : ℕ) (ha : 0 < a) :
    harmonic a r ≤ 13/12 + (r : ℝ) / (4*a) := by
  have hb : 12 * (a : ℝ) * harmonic a r ≤ (budget a r : ℝ) := by
    induction r with
    | zero => simp [harmonic, budget]
    | succ r ih =>
      rw [show harmonic a (r+1) = harmonic a r + 1 / ((a : ℝ) + r) from sum_range_succ _ _,
        mul_add]
      linarith only [ih, charge a r ha]
  have cap : budget a r ≤ 3*r + 13*a := by unfold budget; omega
  have cap' : (budget a r : ℝ) ≤ 3*r + 13*a := by exact_mod_cast cap
  have pos : 0 < (4 : ℝ)*a := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linarith only [hb, cap']

variable {I C : Type*} [Fintype I] [DecidableEq C]
  {E : Election I C} {c : ℕ → C} {h : ℕ}

/-- Any suffix, starting at index `j` after `j` choices, of length `b`. -/
theorem Legal.suffix (run : Legal E c h) {j b : ℕ} (end_eq : j + b = h) :
    (b : ℝ) * gain E c (h-1) ≤ 13/12 * mass E + b * gain E c j / 4 := by
  calc
    _ = ∑ _d ∈ range b, gain E c (h-1) := by simp
    _ ≤ ∑ d ∈ range b, gain E c (j+d) := by
      apply sum_le_sum
      intro d hd
      have := mem_range.mp hd
      exact run.decreasing (by omega) (by omega)
    _ ≤ 13/12 * mass E + (∑ i, E.weight i * hits E c i j b / (denom E c i j : ℝ)) / 4 := by
      rw [gain_identity, mass, mul_sum, div_eq_mul_inv _ (4 : ℝ), sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply le_trans (mul_le_mul_of_nonneg_left
        (harmonic_bound (denom E c i j) (hits E c i j b) (by unfold denom; omega)) (E.nonneg i))
      rw [div_eq_mul_inv _ (4 * _), mul_inv_rev, div_eq_mul_inv _ (denom E c i j : ℝ)]
      exact le_of_eq (by ring)
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right (run.entry_sum end_eq.le) (by norm_num)) _

/-- The last winning score is at most a constant times mean mass per seat. -/
theorem uniform (run : Legal E c h) : (h : ℝ) * gain E c (h-1) ≤ 13/3 * mass E := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    have hp := run.positive
    have g := gain_nonneg E c (h-1)
    by_cases small : h ≤ 2
    · have h2 : (h : ℝ) ≤ 2 := by exact_mod_cast small
      linarith only [mul_le_mul_of_nonneg_right h2 g, gain_le_mass E c (h-1), hp]
    let j := h / 2
    let b := h - j
    have he : j + b = h := by unfold b j; omega
    have half : h ≤ 2*b := by unfold b j; omega
    have cut : b ≤ j+1 := by unfold b j; omega
    have less : j+1 < h := by unfold j; omega
    have prev := ih (j+1) less (run.prefix (Nat.succ_pos j) less.le)
    rw [Nat.add_sub_cancel] at prev
    have scale : (h : ℝ) ≤ 2*b := by exact_mod_cast half
    have cut' : (b : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast cut
    linarith only [run.suffix he, prev, mul_le_mul_of_nonneg_right scale g,
      mul_le_mul_of_nonneg_right cut' (gain_nonneg E c j)]

end Aporilume.SeqPAV
