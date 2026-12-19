module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar certificates for two spikes. The frame, Schur and dimension arguments
are mathematical inputs, not claims about formalized matrix algebra. -/
public section
namespace Aporilume.Anisotropic

/-- Factor the upper endpoint test after clearing positive denominators.
Here m = n - 1 and t,u are excesses over the unit background. -/
theorem threshold (m t u : ℝ) :
    (m + 2*t) * (m*(t*(1+t) + u*(1+u)) + t*u*(2+t+u)) -
      2*t*(1+t) * ((m+1)*m/2 + m*(t+u) + t*u) =
    (u+1) * (u*(m+2*t)*(m+t) - m*t*(1+t)) := by ring

/-- The diagonal defect estimate and row sum imply a quantitative gap. -/
theorem gap {C M e δ H w R F m : ℝ} (hc : 0 < C) (hm : 0 ≤ M)
    (he : 0 < e) (hn : 0 ≤ m) (hr : R ≤ e*δ)
    (hl : H/2 - M*w ≤ R) (hw : C*(w-F) ≤ m*(e*δ)) :
    (H/2 - M*F)*C / (e*(C+m*M)) ≤ δ := by
  apply (div_le_iff₀ (by positivity : 0 < e*(C+m*M))).mpr
  linarith only [mul_le_mul_of_nonneg_left (hl.trans hr) hc.le,
    mul_le_mul_of_nonneg_left hw hm]

/-- Global quadratic certificate, without bounding the moment rectangle. -/
theorem squares {A β K : ℝ} (h : 0 < 4*A - β^2)
    (hk : β^2 ≤ 4*(4*A - β^2)*K) (u v : ℝ) :
    0 ≤ K + u^2/16 + A*v^2/4 - β*(2+u)*v/8 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 16*(4*A - β^2) by positivity)
  linarith only [mul_nonneg h.le (sq_nonneg (u-β*v)),
    sq_nonneg ((4*A - β^2)*v-2*β), hk]

#print axioms threshold
#print axioms gap
#print axioms squares
end Aporilume.Anisotropic
