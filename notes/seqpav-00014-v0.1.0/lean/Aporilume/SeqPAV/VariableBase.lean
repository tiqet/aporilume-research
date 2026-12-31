import Aporilume.SeqPAV.Cap

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

/-- The subtractions in the free-base parameter test are real. -/
def epsilon (r m B : ℕ) : ℝ :=
  H (m-1) * ((B:ℝ)-3) / ((r:ℝ) * ((B:ℝ)-2)) - 1

def delta (r m B : ℕ) : ℝ := epsilon r m B * ((B:ℝ)-1) / (B:ℝ)^m

theorem larger (hs : (r:ℝ) < H (m-1)) : r < m := by
  have t : r < m-1 := by exact_mod_cast hs.trans_le (harmonic_le _)
  omega

theorem chooseBase (hs : (r:ℝ) < H (m-1)) :
    ∃ B : ℕ, 3 < B ∧ H (m-1) / (H (m-1)-r) < (B:ℝ)-2 := by
  have z : 0 < H (m-1) - r := sub_pos.mpr hs
  have one : 1 ≤ H (m-1) / (H (m-1)-r) := by
    rw [le_div_iff₀ z, one_mul]; exact sub_le_self _ (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (H (m-1) / (H (m-1)-r) + 2)
  exact ⟨B, by exact_mod_cast (show (3:ℝ) < B by linarith), by linarith⟩

private theorem power (b : ℝ) (hb : 1 ≤ b) (n : ℕ) : 1 + n*(b-1) ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hp : 0 ≤ (n:ℝ)*(b-1)^2 := by positivity
    linarith only [hp, mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith)]

theorem bounds (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1))
    (hb : 3 < B) (ht : H (m-1) / (H (m-1)-r) < (B:ℝ)-2) :
    0 < epsilon r m B ∧ 0 < delta r m B ∧ delta r m B < 1 := by
  have b3 : (3:ℝ) < B := by exact_mod_cast hb
  have bp : (0:ℝ) < B := by linarith
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  have hp := rp.trans hs
  have b2 : (0:ℝ) < B-2 := by linarith
  have ep : 0 < epsilon r m B := by
    rw [epsilon, sub_pos, lt_div_iff₀ (mul_pos rp b2)]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hs)).mp ht]
  have el : epsilon r m B < H (m-1) := by
    rw [epsilon, sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos rp b2)]
    have e := le_mul_of_one_le_left b2.le r1
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ H (m-1) + 1 by positivity), hp, b2]
  have em : epsilon r m B < m := el.trans ((harmonic_le _).trans_lt
    (Nat.cast_lt.mpr (show m-1 < m by omega)))
  have b1 : (0:ℝ) < B-1 := by linarith
  refine ⟨ep, div_pos (mul_pos ep b1) (pow_pos bp m), ?_⟩
  rw [delta, div_lt_iff₀ (pow_pos bp m)]
  linarith only [mul_lt_mul_of_pos_right em b1, power B (by linarith) m]

end Aporilume.SeqPAV.Cap.Variable
