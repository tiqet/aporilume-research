import Aporilume.SeqPAV.Q1Repair

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

def theta (i : ℕ) := b.D 0 / (1 + (i:ℝ)) * (1 / b.D i - 1 / b.D (i+1))
def loss (u : ℕ) := ∑ i ∈ range k, if u < b.cut (i+1) then b.theta i else 0
def L := ∑ i ∈ range k, K p (b.cut (i+1)) / (1+(i:ℝ)) * (1/b.D i - 1/b.D (i+1))

theorem band_exists {t : ℕ} (ht : t < h) : ∃ i < (k+1), b.InBand i t := by
  suffices ∀ n ≤ (k+1), t < b.cut n → ∃ i < n, b.InBand i t from this (k+1) le_rfl (b.finish.symm ▸ ht)
  intro n
  induction n with
  | zero => simp [b.start]
  | succ n ih =>
    intro hn he
    by_cases hlt : t < b.cut n
    · obtain ⟨i,hi,bi⟩ := ih (by omega) hlt
      exact ⟨i,by omega,bi⟩
    exact ⟨n,by omega,le_of_not_gt hlt,he⟩

theorem delta_pos {i : ℕ} (hi : i+1 < k+1) : 0 ≤ 1 / b.D i - 1 / b.D (i+1) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (b.Dpos (by omega)) (b.mono i (by omega)))

theorem theta_pos {i : ℕ} (hi : i < k) : 0 ≤ b.theta i := by
  have a := b.Dpos (show 0 < (k+1) by omega)
  exact mul_nonneg (by positivity) (b.delta_pos (by omega))

def spent (j : ℕ) := ∑ i ∈ range j, b.theta i

theorem telescope {i j : ℕ} (le : i ≤ j) (hj : j < (k+1)) :
    b.spent j - b.spent i ≤ b.D 0 / (1 + (i:ℝ)) * (1 / b.D i - 1 / b.D j) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j2 ik ih =>
    have p0 := b.Dpos (show 0 < (k+1) by omega)
    have den : 1 + (i:ℝ) ≤ 1 + (j2:ℝ) := by exact_mod_cast Nat.add_le_add_left ik 1
    have step : b.theta j2 ≤ b.D 0 / (1 + (i:ℝ)) * (1 / b.D j2 - 1 / b.D (j2+1)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left p0.le (by positivity) den) (b.delta_pos hj)
    have e : b.spent (j2+1) = b.spent j2 + b.theta j2 := sum_range_succ _ _
    rw [e]
    linarith only [step, ih (by omega)]

theorem budget_lt : b.spent k < 1 := by
  have p0 := b.Dpos (show 0 < (k+1) by omega)
  have pq := b.Dpos (show k < (k+1) by omega)
  have h0 : b.spent 0 = 0 := by simp [spent]
  have t := b.telescope (Nat.zero_le k) (by omega)
  rw [h0, sub_zero, Nat.cast_zero, add_zero, div_one, mul_sub, mul_one_div, div_self p0.ne'] at t
  exact t.trans_lt (sub_lt_self _ (by positivity))

theorem budget : b.spent k ≤ 1 := (b.budget_lt).le

theorem loss_eq {i t : ℕ} (hi : i < (k+1)) (bt : b.InBand i t) :
    b.loss t = b.spent k - b.spent i := by
  have all : ∀ n ≤ k, (∑ l ∈ range n, if t < b.cut (l+1) then b.theta l else 0) =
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
  simpa only [loss, min_eq_left (show i ≤ k by omega)] using all k le_rfl

theorem loss_le (t : ℕ) : b.loss t ≤ 1 := by
  apply le_trans _ (b.budget)
  apply sum_le_sum
  intro i hi
  split
  · exact le_rfl
  · exact b.theta_pos (mem_range.mp hi)

theorem saving : (∑ i ∈ range k, b.theta i * (K p (b.cut (i+1)) / r)) = b.D 0 * b.L / r := by
  rw [L,mul_sum,div_eq_mul_inv (∑ i ∈ range k, _) (r:ℝ),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold theta
  ring

end Cuts

end Aporilume.SeqPAV.Cap.Q1
