module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-! Abstract tangent lifting. No smoothness or spectral hypotheses formalized. -/
public section
namespace Aporilume.Transverse

variable {K E P T : Type} [Ring K] [AddCommGroup E] [AddCommGroup P] [AddCommGroup T]
  [Module K E] [Module K P] [Module K T]

/-- Lift an arbitrary pair of desired differentials by a correction invisible to P. -/
theorem joint (p : E →ₗ[K] P) (t : E →ₗ[K] T) (hp : Function.Surjective p)
    (ht : ∀ b, ∃ v, p v = 0 ∧ t v = b) (a : P) (b : T) :
    ∃ x, p x = a ∧ t x = b := by
  obtain ⟨u, hu⟩ := hp a
  obtain ⟨v, hv, hw⟩ := ht (b - t u)
  exact ⟨v + u, by rw [map_add, hv, zero_add, hu], by rw [map_add, hw, sub_add_cancel]⟩

#print axioms joint
end Aporilume.Transverse
