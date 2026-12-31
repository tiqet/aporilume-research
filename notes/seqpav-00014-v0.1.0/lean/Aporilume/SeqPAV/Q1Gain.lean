import Aporilume.SeqPAV.Q1Removal

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

def M := K p h / b.D 0

def G (r : ℕ) (U : ℝ) :=
  (b.L/r + (t:ℝ)/(((k+t:ℕ):ℝ)*U) - 1) / (b.M + 1 - b.L/r)

theorem cap_bound (a : Pop h r V p) (o : Ordered h p) (last : p (h-1) (h-1) = 1)
    (vp : 0 < V) (hh : 0 < h) : (h:ℝ)/V ≤ Cr r := by
  have hit := liftPop a o hh vp
  rw [last,mul_one] at hit
  exact att_le hit

/-- The actual saving cannot exceed the full mass. -/
theorem denominator (a : Pop h r V p) (hr : 1 ≤ r) : 0 < b.M + 1 - b.L/r := by
  obtain ⟨W,q,hq,le,rest⟩ := b.removal a hr
  have nn : 0 ≤ W := by
    clear le rest
    induction hq with
    | zero => exact le_rfl
    | atom _ _ _ _ _ hw => exact hw
    | add _ _ u v => exact add_nonneg u v
  have dp := b.Dpos (show 0 < k+1 by omega)
  have aux : b.L/r ≤ b.M := by
    rw [M,le_div_iff₀ dp]
    rw [mul_comm,← mul_div_assoc]
    exact (sub_nonneg.mp (nn.trans le)).trans a.mass_K
  linarith

/-- Clear the positive denominator before using K ≥ V. No sign premise on 1-L/r. -/
theorem factor_bound {U W : ℝ} (a : Pop h r V p) (hr : 1 ≤ r) (pos : 0 < b.G r U)
    (cost : W ≤ V + (1-b.L/r)*b.D 0) :
    (1+b.G r U)*W ≤ V + b.D 0 * ((t:ℝ)/(((k+t:ℕ):ℝ)*U)) := by
  have dp := b.Dpos (show 0 < k+1 by omega)
  have eq : b.G r U * (b.M + 1 - b.L/r) = b.L/r + (t:ℝ)/(((k+t:ℕ):ℝ)*U) - 1 :=
    div_mul_cancel₀ _ (b.denominator a hr).ne'
  have e := congrArg (· * b.D 0) eq
  rw [mul_assoc,sub_mul,add_mul,M,div_mul_cancel₀ _ dp.ne'] at e
  apply le_trans (mul_le_mul_of_nonneg_left cost (by positivity))
  linarith only [e,mul_le_mul_of_nonneg_left a.mass_K pos.le]

theorem guarantee {U : ℝ} (a : Pop h r V p) (o : Ordered h p) (last : p (h-1) (h-1) = 1)
    (vp : 0 < V) (hr : 1 ≤ r) (cap : r < k+t) (ub : Cr r ≤ U) :
    ∃ x, Att (k+t) x ∧ (1+b.G r U)*((h:ℝ)/V) ≤ x := by
  have hh : 0 < h := (Nat.zero_le _).trans_lt b.end_lt
  by_cases pos : 0 < b.G r U
  · obtain ⟨W,q,pq,oq,wp,_,cost,ls⟩ := b.combine a o last hr cap
    refine ⟨_,liftPop pq oq hh wp,?_⟩
    have up := zero_lt_one.trans_le ((one_le_cap hr).trans ub)
    have hn : (b.n:ℝ) ≤ U * V := by
      apply le_trans _ ((div_le_iff₀ vp).mp ((cap_bound a o last vp hh).trans ub))
      exact_mod_cast Nat.sub_le h (b.cut k)
    have np : 0 < (b.n:ℝ) := by exact_mod_cast b.hits.trans_le b.room
    have mp : 0 < ((k+t:ℕ):ℝ) := by exact_mod_cast (show 0 < k+t by omega)
    have dp := b.Dpos (show 0 < k+1 by omega)
    have bonus : b.D 0 * ((t:ℝ)/(((k+t:ℕ):ℝ)*U)) ≤
        b.D 0 * t / (((k+t:ℕ):ℝ)*b.n) * V := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ b.D 0 * t * ((k+t:ℕ):ℝ) by positivity)]
    rw [ls,← mul_div_assoc,div_le_div_iff₀ vp wp]
    have le := (b.factor_bound a hr pos cost).trans (add_le_add_right bonus V)
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  · have hit := liftPop (a.widen cap.le) o hh vp
    rw [last,mul_one] at hit
    exact ⟨_,hit,mul_le_of_le_one_left (by positivity) (by linarith [le_of_not_gt pos])⟩

end Cuts

end Aporilume.SeqPAV.Cap.Q1
