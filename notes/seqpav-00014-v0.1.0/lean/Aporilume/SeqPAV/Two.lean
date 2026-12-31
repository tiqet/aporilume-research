module

public import Aporilume.SeqPAV
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous suffix comparisons for weighted forward sequential PAV.
We telescope per voter by one step, not by explicitly enumerating the hit positions. -/

open Finset
public section
noncomputable section
namespace Aporilume.SeqPAV

/-- Note 00013 tail at grid point `n/h`, expressed in terms of `v = h/n` for n positive.
It is the maximum of `2*v*s/(1+s) - 2*s` on the unit interval. -/
private def tail (v : ℝ) : ℝ :=
  if 4 ≤ v then v - 2 else 2 * (Real.sqrt v - 1)^2

private theorem support {v s : ℝ} (hv : 1 ≤ v) (hs : 0 ≤ s) (hu : s ≤ 1) :
    2*v*s/(1+s) - 2*s ≤ tail v := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 1+s)]
  unfold tail
  split
  · rename_i h
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ v-2-2*s by linarith)]
  · linarith only [sq_nonneg (Real.sqrt v - 1 - s), Real.sq_sqrt (by linarith : 0 ≤ v),
      congrArg (fun x : ℝ => x*s) (Real.sq_sqrt (by linarith : 0 ≤ v))]

private theorem contact {v : ℝ} (hv : 1 ≤ v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2*t^2 ≤ tail v ∧ tail v = 2*v*t/(1+t) - 2*t := by
  unfold tail
  split
  · rename_i h
    exact ⟨1, by norm_num, le_rfl, by linarith, by ring⟩
  · rename_i h
    have he := Real.sq_sqrt (by linarith : 0 ≤ v)
    have hp := Real.sqrt_nonneg v
    have lo : 1 ≤ Real.sqrt v := by nlinarith
    refine ⟨Real.sqrt v - 1, sub_nonneg.mpr lo, by nlinarith, le_rfl, ?_⟩
    rw [eq_sub_iff_add_eq, eq_div_iff (by linarith : 1 + (Real.sqrt v - 1) ≠ 0)]
    linarith only [he, congrArg (fun x : ℝ => x * Real.sqrt v) he]

/-- Apply the supports at the two ends of the same cell. The lower support at
its right end proves the multiplier sign, including across the splice. -/
private theorem cell (H n : ℝ) (hn : 0 < n) (hle : n + 1 ≤ H) :
    let A := tail (H/n)
    let B := tail (H/(n+1))
    0 ≤ A-B ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 2*t^2 ≤ A ∧ (n+1)*(A-B)-A ≤ 2*t := by
  have hn' : 0 < n+1 := by positivity
  have hv : 1 ≤ H/n := (one_le_div hn).mpr (by linarith)
  have hw : 1 ≤ H/(n+1) := (one_le_div hn').mpr hle
  obtain ⟨t, ht, ht', ht2, et⟩ := contact hv
  obtain ⟨s, hs, hs', _, es⟩ := contact hw
  constructor
  · apply sub_nonneg.mpr
    rw [es]
    apply le_trans _ (support hv hs hs')
    have hl := div_le_div_of_nonneg_left (show 0 ≤ H by linarith) hn (show n ≤ n+1 by linarith)
    gcongr
  · refine ⟨t, ht, ht', ht2, ?_⟩
    have eq : n * (2*(H/n)*t/(1+t)) = (n+1) * (2*(H/(n+1))*t/(1+t)) := by
      field_simp
    linarith only [eq, congrArg (fun x : ℝ => n*x) et,
      mul_le_mul_of_nonneg_left (support hw ht ht') hn'.le]

/-- Constant-free part of the charge per hit. `i` is the current denominator,
`d` counts strictly later hits. The integrality gap at zero matters. -/
private theorem rank_cost {i d t : ℝ} (hi : 1 ≤ i) (hd : d = 0 ∨ 1 ≤ d)
    (hu : t ≤ 1) :
    ((i+1)*t - d*t^2)*(i+d) ≤ i*(i+1) := by
  rcases hd with rfl | hd
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ i*(i+1) by nlinarith)]
  by_cases le : d ≤ i
  · have dt : d*t ≤ i := (mul_le_of_le_one_right (by linarith) hu).trans le
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ i+1 by linarith) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr dt), mul_nonneg (mul_nonneg (show 0 ≤ d by linarith)
        (sub_nonneg.mpr hd)) (sq_nonneg t)]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*d by linarith)
    have gap : (i+1)*(i+d) ≤ 4*i*d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ d by linarith)]
    linarith only [mul_nonneg (sq_nonneg (2*d*t-(i+1))) (show 0 ≤ i+d by linarith),
      mul_le_mul_of_nonneg_left gap (show 0 ≤ i+1 by linarith)]

/-- `r` hits remain and `i - 1` have been consumed. Reserve 2 per ballot
prorated by the remaining fraction, plus the outstanding suffix penalty.
For an empty trace the first term is 0/0 = 0. -/
private def reserve (H b i r : ℝ) : ℝ :=
  2*r/(i+r-1) + tail (H/b)*r/i

private theorem pay_hit (H n i d : ℝ) (hn : 0 < n) (hle : n+1 ≤ H)
    (hi : 1 ≤ i) (hd : d = 0 ∨ 1 ≤ d) :
    let z := tail (H/n) - tail (H/(n+1))
    reserve H n (i+1) d + z*((n+1)/i - (d+1)/i) ≤ reserve H (n+1) i (d+1) := by
  obtain ⟨_, t, _, hu, ht2, hs⟩ := cell H n hn hle
  have ip : 0 < i := by linarith
  have dp : 0 ≤ d := by rcases hd with h | h <;> linarith
  have hr := rank_cost hi hd hu
  dsimp only [reserve]
  rw [show i+1+d-1 = i+d by ring, show i+(d+1)-1 = i+d by ring]
  field_simp
  linarith only [hr, mul_le_mul_of_nonneg_left hs (show 0 ≤ (i+1)*(i+d) by positivity),
    mul_le_mul_of_nonneg_left ht2 (show 0 ≤ d*(i+d) by positivity)]

private theorem pay_miss (H n i d : ℝ) :
    reserve H n i d + (tail (H/n) - tail (H/(n+1)))*(0 - d/i) =
      reserve H (n+1) i d := by
  unfold reserve
  ring

variable {I C : Type*} [Fintype I] [DecidableEq C]
    {E : Election I C} {c : ℕ → C} {h : ℕ}

private def balance (E : Election I C) (c : ℕ → C) (h j b : ℕ) : ℝ :=
  ∑ v, E.weight v * reserve h b (denom E c v j) (hits E c v j b)

/-- Charge the current comparison against the decrease in the aggregate reserve.
The weight multiplies the whole ballot inequality, including both penalties. -/
private theorem step (run : Legal E c h) (j n : ℕ) (hn : 0 < n) (end_at : j+(n+1) = h) :
    balance E c h (j+1) n ≤ balance E c h j (n+1) := by
  let z := tail ((h : ℝ)/n) - tail ((h : ℝ)/(n+1))
  have nh : (n : ℝ)+1 ≤ h := by exact_mod_cast (show n+1 ≤ h by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz : 0 ≤ z := (cell h n np nh).1
  have slack := mul_nonneg hz (sub_nonneg.mpr (run.entry_sum end_at.le))
  apply le_trans (le_add_of_nonneg_right slack)
  unfold balance gain score
  rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  let a := denom E c v j
  let d := hits E c v (j+1) n
  have hi : 1 ≤ (a : ℝ) := by simp [a, denom]
  have hd : (d : ℝ) = 0 ∨ 1 ≤ (d : ℝ) := by
    exact_mod_cast (show d = 0 ∨ 1 ≤ d by omega)
  have ha : denom E c v (j+1) = a + if c j ∈ E.approves v then 1 else 0 := by
    rw [denom_add]
    simp only [a, hits, sum_range_succ, sum_range_zero, zero_add, add_zero]
  have hr : hits E c v j (n+1) = (if c j ∈ E.approves v then 1 else 0) + d := by
    have eq := denom_add E c v j (n+1)
    rw [show j+(n+1) = j+1+n by omega, denom_add E c v (j+1) n, ha] at eq
    exact Nat.add_left_cancel (eq.symm.trans (Nat.add_assoc _ _ _))
  rw [ha, hr]
  by_cases hit : c j ∈ E.approves v
  · simp only [hit, ite_true, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (d : ℝ)]
    have hp := mul_le_mul_of_nonneg_left (pay_hit h n a d np nh hi hd) (E.nonneg v)
    dsimp only [z, a, d] at *
    convert hp using 1
    ring
  · simp only [hit, ite_false, Nat.add_zero, Nat.zero_add, Nat.cast_add, Nat.cast_one]
    have hm := congrArg (fun x => E.weight v * x) (pay_miss h n a d)
    dsimp only [z, a, d] at *
    exact le_of_eq (by convert hm using 1; ring)

private theorem initial (run : Legal E c h) : balance E c h 0 h ≤ 2 * mass E := by
  have pos : (0 : ℝ) < h := by exact_mod_cast run.length_pos
  have tz : tail ((h : ℝ)/h) = 0 := by
    rw [div_self pos.ne']
    norm_num [tail]
  unfold balance mass
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (E.nonneg v)
  have one : denom E c v 0 = 1 := by simp [denom, hits]
  simp only [reserve, one, Nat.cast_one, tz, zero_mul, zero_div, add_zero,
    add_comm (1 : ℝ), add_sub_cancel_right]
  by_cases empty : hits E c v 0 h = 0
  · simp [empty]
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast empty : (hits E c v 0 h : ℝ) ≠ 0)]

private theorem terminal (run : Legal E c h) :
    (h : ℝ) * gain E c (h-1) ≤ balance E c h (h-1) 1 := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast run.length_pos
  have hs := support hh (s := 1) zero_le_one le_rfl
  have cap : (h : ℝ) ≤ 2 + tail h := by linarith
  unfold balance gain score
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have eq : hits E c v (h-1) 1 = if c (h-1) ∈ E.approves v then 1 else 0 := by
    simp only [hits, sum_range_succ, sum_range_zero, zero_add, add_zero]
  rw [eq]
  split
  · simp only [reserve, Nat.cast_one, div_one, mul_one, add_sub_cancel_right]
    have hp := mul_le_mul_of_nonneg_left cap (div_nonneg (E.nonneg v) (denom_pos E c v (h-1)).le)
    convert hp using 1 <;> ring
  · simp [reserve]

/-- Weighted forward sequential PAV under weak maximality, for any legal prefix. -/
theorem uniform_two (run : Legal E c h) :
    (h : ℝ) * gain E c (h-1) ≤ 2 * mass E := by
  have bound (j n : ℕ) (hn : 0 < n) (eq : j+n = h) : balance E c h j n ≤ 2 * mass E := by
    induction j generalizing n with
    | zero =>
      rw [zero_add] at eq
      rw [eq]
      exact initial run
    | succ j ih => exact (step run j n hn (by omega)).trans (ih (n+1) (by omega) (by omega))
  have hp := run.length_pos
  exact (terminal run).trans (bound (h-1) 1 (by decide) (by omega))

/-- Every feasible unit-threshold mass, not just an optimizer. -/
theorem threshold_two {x : Finset (Fin h) → ℝ} (hh : 0 < h) (f : Feasible x) :
    (h : ℝ) ≤ 2 * ∑ A, x A := by
  have hi := uniform_two (f.legal hh)
  rw [f.mass_eq] at hi
  have lo := mul_le_mul_of_nonneg_left (f.gain_ge hh (h-1) (by omega)) (Nat.cast_nonneg (α := ℝ) h)
  exact (by simpa using lo : (h : ℝ) ≤ h * gain f.election (labels hh) (h-1)).trans hi

/-- The non-strict ratio for the original infimum. -/
theorem alpha_half (hh : 0 < h) : (1 : ℝ)/2 ≤ alpha h / h := by
  rw [le_div_iff₀ (by positivity : 0 < (h : ℝ))]
  apply le_csInf (masses_nonempty hh)
  rintro v ⟨x, f, rfl⟩
  linarith only [threshold_two hh f]

end Aporilume.SeqPAV