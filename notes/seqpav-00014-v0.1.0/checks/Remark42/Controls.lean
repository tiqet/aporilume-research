import Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Boundary cases, non-vacuity and false variants of the expected statements. -/

open Finset
open scoped Classical
noncomputable section
namespace Remark42

/-- Without `H > r` the test on `B` alone is satisfied by division by zero, and the bounds fail. -/
theorem zero_division : ¬ Base 1 2 ∧ Fits 1 2 4 ∧ eps 1 2 4 < 0 ∧ del 1 2 4 < 0 ∧
    ¬ S 1 < S 1 / (1 - del 1 2 4) := by
  have h1 : Hn (2 - 1) = 1 := edges.1
  have e : eps 1 2 4 = -1 / 2 := by unfold eps; rw [h1]; norm_num
  have d : del 1 2 4 = -3 / 32 := by unfold del; rw [e]; norm_num
  refine ⟨edges.2.1, ⟨by decide, by rw [h1]; norm_num⟩, by rw [e]; norm_num, by rw [d]; norm_num, ?_⟩
  have p := (genuine.1 1 le_rfl).2
  rw [d, lt_div_iff₀ (by norm_num)]
  linarith

/-- At `B = 27` the construction promises no gain. -/
theorem no_gain_27 : ¬ S 2 < S 2 / (1 - del 2 5 27) := by
  rw [edges.2.2.2.2.2.2]; simp

/-- `B > 3` is implied by the other condition. It hides nothing. -/
theorem three_redundant {r m B : ℕ} (b : Base r m)
    (h : Hn (m - 1) / (Hn (m - 1) - r) < (B : ℝ) - 2) : 3 < B := by
  obtain ⟨_, _, s⟩ := b
  have z : 0 < Hn (m - 1) - r := sub_pos.mpr s
  have : 1 ≤ Hn (m - 1) / (Hn (m - 1) - r) := by
    rw [le_div_iff₀ z, one_mul]; exact sub_le_self _ (Nat.cast_nonneg r)
  exact_mod_cast (show (3 : ℝ) < B by linarith)

/-- One voter, one approved candidate. -/
def solo : Vote (Fin 1) (Fin 1) := ⟨fun _ _ => True, fun _ => 1, fun _ => zero_le_one⟩

theorem solo_good : Good solo [0] ∧ Obeys solo 1 [0] ∧ rat solo [0] = 1 := by
  refine ⟨⟨by simp [total, solo], by simp, .elect .start (by simp) ?_⟩, ?_, ?_⟩
  · intro y _; rw [Subsingleton.elim y 0]
  · intro i _; simp [past, solo]
  · simp [rat, lastScore, value, past, total, solo]

/-- An actual input goes in and a strictly better cap-3 ratio comes out, with `B = 6`. -/
theorem solo_converted : ∃ q ∈ Val 3, (1728 : ℝ) / 1723 ≤ q := by
  have h2 : Hn (3 - 1) = 3 / 2 := by norm_num [Hn_succ, Hn_zero]
  have b : Base 1 3 := ⟨le_rfl, by decide, by rw [h2]; norm_num⟩
  have f : Fits 1 3 6 := ⟨by decide, by rw [h2]; norm_num⟩
  have d : del 1 3 6 = 5 / 1728 := by unfold del eps; rw [h2]; norm_num
  obtain ⟨g, c, e⟩ := solo_good
  obtain ⟨q, a, le⟩ := conversion 1 3 6 b f (Fin 1) (Fin 1) solo [0] g c (by rw [e]; norm_num)
  refine ⟨q, a, le_trans (le_of_eq ?_) le⟩
  rw [e, d]; norm_num

/-- Zero ratios do occur, so the supremum step must treat them. -/
theorem zero_attained (r : ℕ) : (0 : ℝ) ∈ Val r := by
  let E : Vote (Fin 1) (Fin 1) := ⟨fun _ _ => False, fun _ => 1, fun _ => zero_le_one⟩
  refine ⟨1, 1, E, [0], ⟨by simp [total, E], by simp, .elect .start (by simp) ?_⟩, ?_, ?_⟩
  · intro y _; rw [Subsingleton.elim y 0]
  · intro i _; simp [past, E]
  · simp [rat, lastScore, value, E]

/-- The rule bites: the lighter of two candidates cannot be elected first. -/
def duel : Vote (Fin 2) (Fin 2) := ⟨fun i x => i = x, ![2, 1], fun i => by fin_cases i <;> simp⟩

theorem duel_rule : Run duel [0] ∧ ¬ Run duel [1] := by
  constructor
  · refine .elect .start (by simp) fun y _ => ?_
    fin_cases y <;> simp [value, past, duel]
  · intro h
    cases h with
    | elect _ _ best =>
      have := best 0 (by simp)
      norm_num [value, past, duel] at this

/-- The thresholds in §4, with the predecessor failing each time. -/
theorem thresholds : (Base 1 3 ∧ ¬ Base 1 2) ∧ (Base 2 5 ∧ ¬ Base 2 4) ∧ (Base 3 12 ∧ ¬ Base 3 11) := by
  refine ⟨⟨⟨by decide, by decide, ?_⟩, ?_⟩, ⟨⟨by decide, by decide, ?_⟩, ?_⟩, ⟨by decide, by decide, ?_⟩, ?_⟩
  all_goals first
    | (rintro ⟨_, _, h⟩; norm_num [Hn_succ, Hn_zero] at h)
    | norm_num [Hn_succ, Hn_zero]

theorem small_caps : S 1 < S 3 ∧ S 2 < S 5 ∧ S 3 < S 12 :=
  ⟨strict _ _ thresholds.1.1, strict _ _ thresholds.2.1.1, strict _ _ thresholds.2.2.1⟩

end Remark42
