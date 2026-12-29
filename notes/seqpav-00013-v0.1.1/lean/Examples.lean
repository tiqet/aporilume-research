import Expected
import Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Witnesses against vacuity, checked by the kernel. Janson, Example 7.11, and small prefixes. -/

open Finset

namespace Examples

/-- Ballots {0,1}, {0,2}, {1}, {2}, each with weight 2/3. -/
def A : Fin 4 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1}, {2}]
noncomputable def w : Fin 4 → ℝ := fun _ => 2 / 3

theorem score_table (c : Fin 3 → Fin 3) (t : ℕ) (a : Fin 3) (m : Fin 4 → ℕ)
    (hm : ∀ i, Expected.hits A c t i = m i) :
    Expected.score w A c t a = ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + m i) else 0 := by
  unfold Expected.score w
  exact sum_congr rfl fun i _ => by rw [hm]

def first : Fin 3 → Fin 3 := ![0, 1, 2]
def second : Fin 3 → Fin 3 := ![1, 2, 0]

theorem f0 (a : Fin 3) : Expected.score w A first 0 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![0, 0, 0, 0] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table first 0 a _ (by decide)
theorem f1 (a : Fin 3) : Expected.score w A first 1 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![1, 1, 0, 0] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table first 1 a _ (by decide)
theorem f2 (a : Fin 3) : Expected.score w A first 2 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![2, 1, 1, 0] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table first 2 a _ (by decide)
theorem s0 (a : Fin 3) : Expected.score w A second 0 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![0, 0, 0, 0] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table second 0 a _ (by decide)
theorem s1 (a : Fin 3) : Expected.score w A second 1 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![1, 0, 1, 0] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table second 1 a _ (by decide)
theorem s2 (a : Fin 3) : Expected.score w A second 2 a =
    ∑ i, if a ∈ A i then (2 / 3 : ℝ) / (1 + ((![1, 1, 1, 1] : Fin 4 → ℕ) i : ℝ)) else 0 :=
  score_table second 2 a _ (by decide)

theorem gains_first : Expected.score w A first 0 0 = 4 / 3 ∧ Expected.score w A first 1 1 = 1 ∧
    Expected.score w A first 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [f0, f1, f2] <;>
    simp [Fin.sum_univ_succ, A, Fin.ext_iff] <;> norm_num

theorem gains_second : Expected.score w A second 0 1 = 4 / 3 ∧
    Expected.score w A second 1 2 = 4 / 3 ∧ Expected.score w A second 2 0 = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s0, s1, s2] <;>
    simp [Fin.sum_univ_succ, A, Fin.ext_iff] <;> norm_num

theorem legal_first : Expected.Legal w A first := by
  refine ⟨by decide, ?_⟩
  intro t a av
  fin_cases t <;> fin_cases a <;>
    first
    | exact absurd rfl (av 0 (by decide))
    | exact absurd rfl (av 1 (by decide))
    | (simp only [first] at *
       change Expected.score w A first _ _ ≤ Expected.score w A first _ _
       simp only [f0, f1, f2]
       simp [Fin.sum_univ_succ, A, Fin.ext_iff])

theorem legal_second : Expected.Legal w A second := by
  refine ⟨by decide, ?_⟩
  intro t a av
  fin_cases t <;> fin_cases a <;>
    first
    | exact absurd rfl (av 0 (by decide))
    | exact absurd rfl (av 1 (by decide))
    | (simp only [second] at *
       change Expected.score w A second _ _ ≤ Expected.score w A second _ _
       simp only [s0, s1, s2]
       norm_num [Fin.sum_univ_succ, A, Fin.ext_iff])

/-- A legal prefix whose last gain is zero, and a stronger outsider that forbids a prefix. -/
theorem zero_end : Expected.Legal (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ({0} : Finset (Fin 3)))
    (![0, 1] : Fin 2 → Fin 3) ∧
    Expected.score (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ({0} : Finset (Fin 3)))
      (![0, 1] : Fin 2 → Fin 3) 1 1 = 0 := by
  refine ⟨⟨by decide, ?_⟩, by simp [Expected.score]⟩
  intro t a av
  fin_cases t <;> fin_cases a <;>
    first
    | exact absurd rfl (av 0 (by decide))
    | simp [Expected.score, Expected.hits]

theorem outsider : ¬ Expected.Legal (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ({0} : Finset (Fin 3)))
    (![1] : Fin 1 → Fin 3) := by
  intro run
  have := run.2 0 0 (fun s hs => absurd hs (by omega))
  simp [Expected.score, Expected.hits] at this
  norm_num at this

/-- The same ballots as a point of the program: mass 8/3, feasible in the pinned definition. -/
noncomputable def x (S : Finset (Fin 3)) : ℝ := ∑ i, if A i = S then 2 / 3 else 0

theorem lp_eq (k j : Fin 3) : Expected.lpScore x k j =
    ∑ i, if j ∈ A i then (2 / 3 : ℝ) / (1 + (#{s ∈ A i | s < k} : ℝ)) else 0 := by
  unfold Expected.lpScore x
  have : ∀ S : Finset (Fin 3), (if j ∈ S then
      (∑ i, if A i = S then (2 / 3 : ℝ) else 0) / (1 + (#{s ∈ S | s < k} : ℝ)) else 0) =
      ∑ i, if A i = S then (if j ∈ A i then (2 / 3 : ℝ) / (1 + (#{s ∈ A i | s < k} : ℝ)) else 0)
        else 0 := by
    intro S
    split
    · rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      by_cases e : A i = S
      · subst e; simp [*]
      · simp [e]
    · symm
      refine sum_eq_zero fun i _ => ?_
      by_cases e : A i = S
      · subst e; simp [*]
      · simp [e]
  rw [sum_congr rfl fun S _ => this S, sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem lp_run (k j : Fin 3) : Expected.lpScore x k j = Expected.score w A first k j := by
  rw [lp_eq]
  unfold Expected.score w
  refine sum_congr rfl fun i _ => ?_
  have : ∀ (i : Fin 4) (k : Fin 3), #{s ∈ A i | s < k} = Expected.hits A first k i := by decide
  rw [this]

theorem feasible_x : Aporilume.SeqPAV.Feasible x := by
  rw [Bridge.feasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    exact sum_nonneg fun i _ => by split <;> norm_num
  · refine sum_eq_zero fun i _ => ite_eq_right ?_
    revert i
    decide
  · intro k j lt
    rw [lp_run, lp_run]
    have e : ∀ k : Fin 3, first k = k := by decide
    have := legal_first.2 k j (fun s hs => by rw [e]; exact (hs.trans lt).ne)
    rwa [e] at this
  · intro k
    rw [lp_run]
    have g := gains_first
    fin_cases k
    · exact le_of_lt (by change 1 < Expected.score w A first 0 0; rw [g.1]; norm_num)
    · exact g.2.1.ge
    · exact g.2.2.ge

theorem mass_x : (8 / 3 : ℝ) ∈ Aporilume.SeqPAV.masses 3 := by
  refine ⟨x, feasible_x, ?_⟩
  unfold x
  rw [sum_comm]
  simp
  norm_num

end Examples

#print axioms Examples.gains_first
#print axioms Examples.gains_second
#print axioms Examples.legal_first
#print axioms Examples.legal_second
#print axioms Examples.zero_end
#print axioms Examples.outsider
#print axioms Examples.mass_x
