import Aporilume.SeqPAV.VariableCuts

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h r m B : ℕ} {V : ℝ} {p : Mat}

namespace Partition
variable (b : Partition p h m B)

theorem cut_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : b.cut i ≤ b.cut j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (b.inc k (by omega)).le

theorem band_exists {t : ℕ} (ht : t < h) : ∃ i < m, b.InBand i t := by
  suffices ∀ n ≤ m, t < b.cut n → ∃ i < n, b.InBand i t from this m le_rfl (b.finish.symm ▸ ht)
  intro n
  induction n with
  | zero => simp [b.start]
  | succ n ih =>
    intro hn he
    by_cases hlt : t < b.cut n
    · obtain ⟨i,hi,bi⟩ := ih (by omega) hlt
      exact ⟨i,by omega,bi⟩
    exact ⟨n,by omega,le_of_not_gt hlt,he⟩

theorem Dpos {i : ℕ} (hi : i < m) : 0 < b.D i := b.pos i hi

theorem delta_pos {i : ℕ} (hi : i+1 < m) :
    0 ≤ 1 / b.D i - 1 / b.D (i+1) := by
  have p0 := b.Dpos (show i < m by omega)
  have hb : (3:ℝ) < B := by exact_mod_cast b.base
  have db : ((B:ℝ)-2) * b.D i ≤ b.D (i+1) := b.growth i hi
  exact sub_nonneg.mpr (one_div_le_one_div_of_le p0
    ((le_mul_of_one_le_left p0.le (by linarith : 1 ≤ (B:ℝ)-2)).trans db))

theorem theta_pos {i : ℕ} (hi : i < m-1) : 0 ≤ b.theta i := by
  have a := b.Dpos (show 0 < m by omega)
  exact mul_nonneg (by positivity) (b.delta_pos (by omega))

def spent (j : ℕ) := ∑ i ∈ range j, b.theta i

theorem telescope {i j : ℕ} (le : i ≤ j) (hj : j < m) :
    b.spent j - b.spent i ≤ b.D 0 / (1 + (i:ℝ)) * (1 / b.D i - 1 / b.D j) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ k ik ih =>
    have p0 := b.Dpos (show 0 < m by omega)
    have den : 1 + (i:ℝ) ≤ 1 + (k:ℝ) := by exact_mod_cast Nat.add_le_add_left ik 1
    have step : b.theta k ≤ b.D 0 / (1 + (i:ℝ)) * (1 / b.D k - 1 / b.D (k+1)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left p0.le (by positivity) den) (b.delta_pos hj)
    have e : b.spent (k+1) = b.spent k + b.theta k := sum_range_succ _ _
    rw [e]
    linarith only [step, ih (by omega)]

theorem budget_lt (hm : 2 ≤ m) : b.spent (m-1) < 1 := by
  have p0 := b.Dpos (show 0 < m by omega)
  have pq := b.Dpos (show m-1 < m by omega)
  have h0 : b.spent 0 = 0 := by simp [spent]
  have t := b.telescope (Nat.zero_le (m-1)) (by omega)
  rw [h0, sub_zero, Nat.cast_zero, add_zero, div_one, mul_sub, mul_one_div, div_self p0.ne'] at t
  exact t.trans_lt (sub_lt_self _ (by positivity))

theorem budget (hm : 2 ≤ m) : b.spent (m-1) ≤ 1 := (b.budget_lt hm).le

theorem loss_eq {i t : ℕ} (hi : i < m) (bt : b.InBand i t) :
    b.loss t = b.spent (m-1) - b.spent i := by
  have all : ∀ n ≤ m-1, (∑ l ∈ range n, if t < b.cut (l+1) then b.theta l else 0) =
      b.spent n - b.spent (min i n) := by
    intro n
    induction n with
    | zero => simp [spent]
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      by_cases ni : n < i
      · have ln := (b.cut_le (show n+1 ≤ i by omega) hi.le).trans bt.1
        rw [ite_eq_right (not_lt.mpr ln), min_eq_right (by omega), min_eq_right (by omega)]
        simp
      · have ln := bt.2.trans_le (b.cut_le (show i+1 ≤ n+1 by omega) (by omega))
        rw [ite_eq_left ln, min_eq_left (by omega), min_eq_left (by omega)]
        unfold spent
        rw [sum_range_succ]
        ring
  simpa only [loss, min_eq_left (show i ≤ m-1 by omega)] using all (m-1) le_rfl

theorem loss_le (hm : 2 ≤ m) (t : ℕ) : b.loss t ≤ 1 := by
  apply le_trans _ (b.budget hm)
  apply sum_le_sum
  intro i hi
  split
  · exact le_rfl
  · exact b.theta_pos (mem_range.mp hi)

/-- The extra B-dependent factor is retained, not rounded down to one half. -/
theorem per_cut {i : ℕ} (hi : i < m-1) :
    b.D 0 / (1 + (i:ℝ)) * (((B:ℝ)-3) / (B-2)) ≤ b.theta i * b.D i := by
  have hb : (3:ℝ) < B := by exact_mod_cast b.base
  have b2 : (0:ℝ) < B-2 := by linarith
  have x := b.Dpos (show i < m by omega)
  have y := b.Dpos (show i+1 < m by omega)
  have db : ((B:ℝ)-2) * b.D i ≤ b.D (i+1) := b.growth i (by omega)
  have pp := b.Dpos (show 0 < m by omega)
  rw [theta, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_mul, one_div_mul_cancel x.ne', one_div_mul_eq_div]
  field_simp
  linarith only [db]

theorem saving (a : Pop h r V p) (hr : 1 ≤ r) :
    (1+epsilon r m B)*b.D 0 ≤ ∑ i ∈ range (m-1), b.theta i * (K p (b.cut (i+1)) / r) := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  calc
    (1+epsilon r m B)*b.D 0 =
        H (m-1) * (b.D 0 * (((B:ℝ)-3) / (B-2)) / r) := by
      unfold epsilon
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [H, sum_mul]
      apply sum_le_sum
      intro i hi
      have im := mem_range.mp hi
      have kl : 0 ≤ K p (b.cut i) := sum_nonneg (fun j _ => a.nonnegative j j)
      have dl : b.D i ≤ K p (b.cut (i+1)) := sub_le_self _ kl
      rw [← mul_div_assoc, ← mul_div_assoc (b.theta i)]
      apply div_le_div_of_nonneg_right _ rp.le
      apply le_trans _ (mul_le_mul_of_nonneg_left dl (b.theta_pos im))
      apply le_trans _ (b.per_cut im)
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)

end Partition

end Aporilume.SeqPAV.Cap.Variable
