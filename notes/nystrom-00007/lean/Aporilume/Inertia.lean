module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Signed inertia certificate. The spectral lift and diagonal estimate
are external; the finite-sum and negative-coordinate dimension steps are verified. -/
open Finset Module
public section
namespace Aporilume.Inertia

/-- Homogeneous coefficient bounds for a k-subset of the coordinates. -/
theorem window {α : Type} (S I : Finset α) (a : α → ℝ) (sub : I ⊆ S)
    (hk : 1 ≤ I.card) :
    -(∑ i ∈ S, a i ^ 2) ≤ (∑ i ∈ I, a i)^2 - (∑ i ∈ I, a i ^ 2) ∧
    (∑ i ∈ I, a i)^2 - (∑ i ∈ I, a i ^ 2) ≤ (I.card - 1 : ℝ) * ∑ i ∈ S, a i ^ 2 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => a i ^ 2) sub
    (fun i _ _ => sq_nonneg (a i))
  have cs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have pos : 0 ≤ (I.card : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  constructor
  · linarith [sq_nonneg (∑ i ∈ I, a i)]
  · linarith [mul_le_mul_of_nonneg_left h pos]

/-- Balanced signed mass times a bounded coefficient, without probabilistic assumptions. -/
theorem balanced {α : Type} (S : Finset α) (z c : α → ℝ) (l u ε : ℝ)
    (hz : ∑ i ∈ S, z i = 0) (hp : ∑ i ∈ S, max (z i) 0 ≤ ε)
    (hu : l ≤ u) (hc : ∀ i ∈ S, l ≤ c i ∧ c i ≤ u) :
    ∑ i ∈ S, z i * c i ≤ (u-l)*ε := by
  have step (i : α) (hi : i ∈ S) : z i * c i ≤ (u-l) * max (z i) 0 + l * z i := by
    rcases le_total (z i) 0 with h | h
    · rw [max_eq_right h]
      linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hc i hi).1)]
    · rw [max_eq_left h]
      linarith [mul_le_mul_of_nonneg_left (hc i hi).2 h]
  have h := sum_le_sum step
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hz, mul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu))

/-- If the pullback is nonnegative on the kernel of its negative-coordinate
map into a smaller space, a nonzero direction certifies the scalar bound. -/
theorem bridge {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [Module.Finite ℝ F] (neg : E →ₗ[ℝ] F) (form energy : E → ℝ) (b c δ : ℝ)
    (dim : finrank ℝ F < finrank ℝ E) (hc : 0 < c)
    (pos : ∀ x, x ≠ 0 → 0 < energy x)
    (kernel : ∀ x, neg x = 0 → 0 ≤ form x)
    (upper : ∀ x, form x ≤ (-2*b+c*δ)*energy x) : 2*b/c ≤ δ := by
  have fail : ¬Function.Injective neg := fun h =>
    (not_le_of_gt dim) (LinearMap.finrank_le_finrank_of_injective h)
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨x,y,hxy,hne⟩ := fail
  have h := (kernel (x-y) (by rw [map_sub, hxy, sub_self])).trans (upper (x-y))
  have h' := nonneg_of_mul_nonneg_left h (pos _ (sub_ne_zero.mpr hne))
  apply (div_le_iff₀ hc).mpr
  linarith

#print axioms window
#print axioms balanced
#print axioms bridge
end Aporilume.Inertia
