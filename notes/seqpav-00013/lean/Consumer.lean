import Aporilume.SeqPAV

open Aporilume.SeqPAV Finset Filter Topology

-- Exercise the exported objects without importing any internal module directly.
example {I C : Type} [Fintype I] [DecidableEq C] (E : Election I C)
    (c : ℕ → C) (h : ℕ) (run : Legal E c h) :
    (h : ℝ) * score E c (h-1) (c (h-1)) ≤ 13/3 * ∑ i, E.weight i :=
  uniform run

example (h : ℕ) (hh : 0 < h) (x : Finset (Fin h) → ℝ) (f : Feasible x) :
    Legal f.election (labels hh) h ∧ 3 * (h : ℝ) ≤ 13 * ∑ A, x A :=
  ⟨f.legal hh, threshold_bound hh f⟩

example : ¬ Tendsto (fun n : ℕ => sInf (masses n) / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
  not_tendsto_zero

#check Aporilume.SeqPAV.Election
#check Aporilume.SeqPAV.mass
#check Aporilume.SeqPAV.hits
#check Aporilume.SeqPAV.denom
#check Aporilume.SeqPAV.score
#check Aporilume.SeqPAV.gain
#check Aporilume.SeqPAV.Available
#check Aporilume.SeqPAV.Legal
#check Aporilume.SeqPAV.denom_pos
#check Aporilume.SeqPAV.denom_add
#check Aporilume.SeqPAV.score_antitone
#check Aporilume.SeqPAV.gain_nonneg
#check Aporilume.SeqPAV.gain_le_mass
#check Aporilume.SeqPAV.Legal.prefix
#check Aporilume.SeqPAV.Legal.entry
#check Aporilume.SeqPAV.Legal.decreasing
#check Aporilume.SeqPAV.harmonic
#check Aporilume.SeqPAV.entry_identity
#check Aporilume.SeqPAV.gain_identity
#check Aporilume.SeqPAV.Legal.entry_sum
#check Aporilume.SeqPAV.harmonic_bound
#check Aporilume.SeqPAV.Legal.suffix
#check Aporilume.SeqPAV.uniform
#check Aporilume.SeqPAV.earlier
#check Aporilume.SeqPAV.lpScore
#check Aporilume.SeqPAV.Feasible
#check Aporilume.SeqPAV.labels
#check Aporilume.SeqPAV.label_eq
#check Aporilume.SeqPAV.Feasible.election
#check Aporilume.SeqPAV.Feasible.mass_eq
#check Aporilume.SeqPAV.Feasible.hits_eq
#check Aporilume.SeqPAV.Feasible.score_eq
#check Aporilume.SeqPAV.Feasible.gain_ge
#check Aporilume.SeqPAV.labels_available
#check Aporilume.SeqPAV.Feasible.legal
#check Aporilume.SeqPAV.threshold_bound
#check Aporilume.SeqPAV.masses
#check Aporilume.SeqPAV.alpha
#check Aporilume.SeqPAV.unanimous
#check Aporilume.SeqPAV.unanimous_score
#check Aporilume.SeqPAV.unanimous_feasible
#check Aporilume.SeqPAV.masses_nonempty
#check Aporilume.SeqPAV.masses_bddBelow
#check Aporilume.SeqPAV.alpha_ratio
#check Aporilume.SeqPAV.not_tendsto_zero

#print axioms Aporilume.SeqPAV.Election
#print axioms Aporilume.SeqPAV.mass
#print axioms Aporilume.SeqPAV.hits
#print axioms Aporilume.SeqPAV.denom
#print axioms Aporilume.SeqPAV.score
#print axioms Aporilume.SeqPAV.gain
#print axioms Aporilume.SeqPAV.Available
#print axioms Aporilume.SeqPAV.Legal
#print axioms Aporilume.SeqPAV.denom_pos
#print axioms Aporilume.SeqPAV.denom_add
#print axioms Aporilume.SeqPAV.score_antitone
#print axioms Aporilume.SeqPAV.gain_nonneg
#print axioms Aporilume.SeqPAV.gain_le_mass
#print axioms Aporilume.SeqPAV.Legal.prefix
#print axioms Aporilume.SeqPAV.Legal.entry
#print axioms Aporilume.SeqPAV.Legal.decreasing
#print axioms Aporilume.SeqPAV.harmonic
#print axioms Aporilume.SeqPAV.entry_identity
#print axioms Aporilume.SeqPAV.gain_identity
#print axioms Aporilume.SeqPAV.Legal.entry_sum
#print axioms Aporilume.SeqPAV.harmonic_bound
#print axioms Aporilume.SeqPAV.Legal.suffix
#print axioms Aporilume.SeqPAV.uniform
#print axioms Aporilume.SeqPAV.earlier
#print axioms Aporilume.SeqPAV.lpScore
#print axioms Aporilume.SeqPAV.Feasible
#print axioms Aporilume.SeqPAV.labels
#print axioms Aporilume.SeqPAV.label_eq
#print axioms Aporilume.SeqPAV.Feasible.election
#print axioms Aporilume.SeqPAV.Feasible.mass_eq
#print axioms Aporilume.SeqPAV.Feasible.hits_eq
#print axioms Aporilume.SeqPAV.Feasible.score_eq
#print axioms Aporilume.SeqPAV.Feasible.gain_ge
#print axioms Aporilume.SeqPAV.labels_available
#print axioms Aporilume.SeqPAV.Feasible.legal
#print axioms Aporilume.SeqPAV.threshold_bound
#print axioms Aporilume.SeqPAV.masses
#print axioms Aporilume.SeqPAV.alpha
#print axioms Aporilume.SeqPAV.unanimous
#print axioms Aporilume.SeqPAV.unanimous_score
#print axioms Aporilume.SeqPAV.unanimous_feasible
#print axioms Aporilume.SeqPAV.masses_nonempty
#print axioms Aporilume.SeqPAV.masses_bddBelow
#print axioms Aporilume.SeqPAV.alpha_ratio
#print axioms Aporilume.SeqPAV.not_tendsto_zero
