import Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Edge cases and negative controls. Each one is a kernel-checked fact, not a build failure. -/

open Finset Filter Topology

namespace Verify

/-- Dropping the harmonic hypothesis makes the fixed-base bound false, already at `r = m = 2`. -/
theorem harmonic_needed : ¬ Theorem12 (fun _ _ => True) := by
  intro h
  obtain ⟨_, a, b, _⟩ := h 2 2 (by norm_num) le_rfl trivial
  exact lt_irrefl _ (b.trans_le a)

/-- At cap zero only the ratio 0 occurs, so zero ratios are attainable and are not excluded. -/
theorem ratios_zero : ratios 0 = {0} := by
  ext q
  constructor
  · rintro ⟨v, k, n, A, w, c, a, cap, rfl⟩
    have z : score A w c n (c (Fin.last n)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      split
      next hx =>
        rcases (a.nonneg i).eq_or_lt with e | p
        · simp [← e]
        · have := card_eq_zero.mp (Nat.le_zero.mp (cap i p))
          have mem : Fin.last n ∈ ({u : Fin (n+1) | c u ∈ A i} : Finset _) := by simpa using hx
          rw [this] at mem
          simp at mem
      next => rfl
    simp [ratio, z]
  · rintro rfl
    refine ⟨1, 1, 0, fun _ => ∅, fun _ => 1, fun _ => 0, ⟨by simp, by simp, ?_, ?_⟩, ?_, ?_⟩
    · intro u v _; exact Subsingleton.elim (α := Fin 1) _ _
    · intro s x _; simp [score]
    · intro i _; simp [total]
    · simp [ratio, score]

/-- So `1 ≤ r` is needed for strictness. -/
theorem positive_cap_needed (m : ℕ) : CC 0 = 0 ∧ ¬ CC 0 < CC 0 / fac m := by
  have : CC 0 = 0 := by unfold CC; rw [ratios_zero]; exact csSup_singleton 0
  simp [this]

/-! ### The hypotheses can be met, and S is weaker than R -/

noncomputable def Hq : ℕ → ℚ
  | 0 => 0
  | n+1 => Hq n + 1 / ((n+1 : ℕ) : ℚ)

theorem Hq_eq (n : ℕ) : H n = (Hq n : ℝ) := by
  induction n with
  | zero => simp [H, Hq]
  | succ n ih =>
    rw [H_succ, ih, Hq]; push_cast; rfl

theorem gap_one : 3 / ((4:ℝ)^32 - 3) ≤ Cstar - CC 1 := by
  refine (theorem12_S 1 32 le_rfl (by norm_num) ?_).2.2.2
  unfold hypS
  rw [Hq_eq]
  have : (4:ℚ) * 1 ≤ Hq 31 := by decide +kernel
  exact_mod_cast this

/-- `m = 1675` is the least value S allows at `r = 2`, and R does not allow it. -/
theorem two_1675 : hypS 2 1675 ∧ ¬ hypS 2 1674 ∧ ¬ hypR 2 1675 := by
  have a : (4:ℚ) * 2 ≤ Hq 1674 := by decide +kernel
  have b : Hq 1673 < (4:ℚ) * 2 := by decide +kernel
  have c : Hq 1674 < (4:ℚ) * 2 * Hq 2 := by decide +kernel
  unfold hypS hypR
  rw [Hq_eq, Hq_eq, Hq_eq, not_le, not_le]
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

/-! ### The rule: outsiders, ties, zero weights, approvals outside the prefix -/

/-- A stronger name outside the prefix makes the run illegal. -/
theorem outsider : ¬ Greedy (n := 0) (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ![1, 2] ![0] := by
  intro g
  have := g.2 0 1 (by simp)
  norm_num [score, before, Fin.sum_univ_two] at this

/-- Both sides of a tie are legal. -/
theorem tie (x : Fin 2) : Run (n := 0) (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ![1, 1] ![x] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · norm_num [Fin.sum_univ_two]
  · intro u v _; exact Subsingleton.elim (α := Fin 1) _ _
  · intro s y _
    fin_cases x <;> fin_cases y <;> fin_cases s <;>
      norm_num [score, before, Fin.sum_univ_two]

/-- A zero-weight voter with two hits does not break cap 1, and a last score of zero is legal. -/
theorem zero_weight :
    let A : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let c : Fin 2 → Fin 2 := ![0, 1]
    Run (n := 1) A ![1, 0] c ∧ CapAt (n := 1) 1 A ![1, 0] c ∧ total (n := 1) A c 1 = 2 ∧
      ratio (n := 1) A ![1, 0] c = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, ?_⟩
  · intro i; fin_cases i <;> simp
  · norm_num [Fin.sum_univ_two]
  · decide
  · intro s y hy
    fin_cases s <;> fin_cases y
    · norm_num [score, before, Fin.sum_univ_two]
    · norm_num [score, before, Fin.sum_univ_two]
    · exact absurd rfl (hy 0 (by decide))
    · norm_num [score, before, Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · decide
    · simp at hi
  · norm_num [ratio, score, Fin.sum_univ_two, Fin.last]

/-- The cap ignores approvals outside the prefix. -/
theorem outside_prefix :
    CapAt (n := 0) 1 (![{0, 1}] : Fin 1 → Finset (Fin 2)) ![1] ![0] ∧
      (![{0, 1}] : Fin 1 → Finset (Fin 2)) 0 = {0, 1} := by
  refine ⟨?_, rfl⟩
  intro i _; fin_cases i; decide

/-! ### The order after removal can be illegal -/

open Aporilume.SeqPAV.Cap in
/-- One ballot on two names, cut after the first. The split satisfies the implementation's own
specification, the input order is legal and the output order is not. -/
theorem removal_breaks_order : Ordered 2 (unitScore {0, 1}) ∧
    ∃ q : Mat, Pop 2 2 (1/2) q ∧
      (∀ s t : ℕ, s ≤ t → q s t = if t < 1 then 0 else unitScore {0, 1} (max s 1) t) ∧
      ¬ Ordered 2 q := by
  constructor
  · intro s t st ht
    have : (s = 0 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [unitScore]
  · have ct : count {0, 1} 1 = 1 := by decide
    obtain ⟨q, pq, e⟩ := marker (h := 2) (r := 2) {0, 1} (by decide) (by simp) (by decide) 1
    refine ⟨q, ?_, e, fun o => ?_⟩
    · have : 1 - ((count {0, 1} 1 : ℕ) : ℝ) / (({0, 1} : Finset ℕ).card : ℝ) = 1/2 := by
        rw [ct]; norm_num
      rwa [this] at pq
    · have := o 0 1 (by omega) (by omega)
      rw [e 0 1 (by omega), e 0 0 le_rfl] at this
      norm_num [unitScore, ct] at this

end Verify
