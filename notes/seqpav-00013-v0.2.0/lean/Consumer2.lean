module

import Aporilume.SeqPAV.Two

open Aporilume.SeqPAV Finset

-- Use the P7 primitives directly, not the proof's potential or any wrappers.
example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C}
    {c : ℕ → C} {h : ℕ} (run : Legal E c h) :
    (h : ℝ) * score E c (h - 1) (c (h - 1)) ≤ 2 * ∑ i, E.weight i :=
  uniform_two run

example {h : ℕ} (hh : 0 < h) {x : Finset (Fin h) → ℝ} (f : Feasible x) :
    (h : ℝ) ≤ 2 * ∑ A, x A := threshold_two hh f

example {h : ℕ} (hh : 0 < h) :
    (1 : ℝ) / 2 ≤ sInf {v | ∃ x : Finset (Fin h) → ℝ, Feasible x ∧ v = ∑ A, x A} / h :=
  alpha_half hh

#check Aporilume.SeqPAV.uniform_two
#check Aporilume.SeqPAV.threshold_two
#check Aporilume.SeqPAV.alpha_half
#print axioms Aporilume.SeqPAV.uniform_two
#print axioms Aporilume.SeqPAV.threshold_two
#print axioms Aporilume.SeqPAV.alpha_half
