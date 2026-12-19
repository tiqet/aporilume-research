module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From a count of low diagonal entries to trace bounds.
The inertia count and spectral moment constraints are supplied externally. -/
open Finset
public section
namespace Aporilume.Trace
variable {α : Type} [DecidableEq α]

/-- The selected m coordinates can be bounded in aggregate, not just individually. -/
theorem aggregate (S : Finset α) (v : α → ℝ) (m : ℕ) (D c k ε : ℝ)
    (hm : m < S.card) (count : (S.filter fun i => v i < -k*ε).card ≤ m)
    (lower : ∀ J ⊆ S, J.card = m → -D-c*ε ≤ ∑ i ∈ J, v i) :
    -(∑ i ∈ S, v i) - D ≤ (c + ((S.card-m : ℕ) : ℝ)*k)*ε := by
  obtain ⟨J,sub,js,hj⟩ := exists_subsuperset_card_eq (filter_subset _ S) count hm.le
  have rem : ∑ _i ∈ S \ J, -k*ε ≤ ∑ i ∈ S \ J, v i := by
    refine sum_le_sum fun i hi => le_of_not_gt fun h => ?_
    exact (mem_sdiff.mp hi).2 (sub (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset js, hj, sum_sdiff_eq_sub js] at rem
  linarith only [rem, lower J js hj]

theorem sign_count (S : Finset α) (v : α → ℝ) (m : ℕ) (D η k ε : ℝ)
    (hm : m < S.card) (count : (S.filter fun i => v i < -k*ε).card ≤ m)
    (lower : ∀ i ∈ S, -D-2*|η| * ε ≤ v i) :
    -(∑ i ∈ S, v i) - m*D ≤ (2*m*|η| + ((S.card-m : ℕ) : ℝ)*k)*ε := by
  apply aggregate S v m (m*D) (2*m*|η|) k ε hm count
  intro J js hj
  have h : ∑ _i ∈ J, (-D-2*|η| * ε) ≤ ∑ i ∈ J, v i := sum_le_sum fun i hi => lower i (js hi)
  rw [sum_const, nsmul_eq_mul, hj] at h
  linarith only [h]

omit [DecidableEq α] in
/-- A threshold dual for the m smallest costs; f is an independent cap per column. -/
theorem capacity (S : Finset α) (a f : α → ℝ) (θ m : ℝ)
    (nonneg : ∀ i ∈ S, 0 ≤ f i) (cap : ∀ i ∈ S, f i ≤ 1) (mass : ∑ i ∈ S, f i = m) :
    m*θ + (∑ i ∈ S, min 0 (a i-θ)) ≤ ∑ i ∈ S, f i*a i := by
  rw [← mass, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rcases le_total (a i) θ with h | h
  · rw [min_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr (cap i hi)) (sub_nonneg.mpr h)]
  · rw [min_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (nonneg i hi) (sub_nonneg.mpr h)]

#print axioms aggregate
#print axioms sign_count
#print axioms capacity
end Aporilume.Trace
