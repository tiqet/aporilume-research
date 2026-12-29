module

public import Aporilume.SeqPAV.Bound
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Janson §7.4 (7.25)–(7.32), Problem 7.16. Candidates are labelled in election
order. The LP below is independent of `Legal`; its empty coordinate is fixed to zero.
No attainment assumption is needed to exclude convergence to zero. -/

open Finset Filter Topology
@[expose] public section
noncomputable section
namespace Aporilume.SeqPAV

variable {h : ℕ}

/-- Count approved labels strictly below the current one. -/
def earlier (A : Finset (Fin h)) (t : Fin h) : ℕ :=
  ((range t.val).filter fun d => ∃ a ∈ A, a.val = d).card

def lpScore (x : Finset (Fin h) → ℝ) (t y : Fin h) : ℝ :=
  ∑ A, if y ∈ A then x A / ((1 + earlier A t : ℕ) : ℝ) else 0

structure Feasible (x : Finset (Fin h) → ℝ) : Prop where
  blank : x ∅ = 0
  nonneg : ∀ A, 0 ≤ x A
  threshold : ∀ t, 1 ≤ lpScore x t t
  later : ∀ t y, t < y → lpScore x t y ≤ lpScore x t t

/-- The extension beyond the first h positions is immaterial. -/
def labels (hh : 0 < h) (t : ℕ) : Fin h := ⟨t % h, Nat.mod_lt _ hh⟩

theorem label_eq (hh : 0 < h) (t : Fin h) : labels hh t.val = t :=
  Fin.ext (Nat.mod_eq_of_lt t.isLt)

variable {x : Finset (Fin h) → ℝ}

def Feasible.election (f : Feasible x) : Election (Finset (Fin h)) (Fin h) :=
  ⟨id, x, f.nonneg⟩

theorem Feasible.mass_eq (f : Feasible x) : mass f.election = ∑ A, x A := rfl

theorem Feasible.hits_eq (f : Feasible x) (hh : 0 < h) (t : Fin h) (A : Finset (Fin h)) :
    hits f.election (labels hh) A 0 t.val = earlier A t := by
  rw [earlier, card_filter, hits]
  apply sum_congr rfl
  intro d hd
  have dh := (mem_range.mp hd).trans t.isLt
  have eq : labels hh (0 + d) = (⟨d, dh⟩ : Fin h) := by
    rw [zero_add]
    exact label_eq hh ⟨d, dh⟩
  rw [eq]
  change (if (⟨d, dh⟩ : Fin h) ∈ A then 1 else 0) = _
  have iff : (⟨d, dh⟩ : Fin h) ∈ A ↔ ∃ a ∈ A, a.val = d := by
    constructor
    · exact fun ha => ⟨_, ha, rfl⟩
    · rintro ⟨a, ha, he⟩
      exact (Fin.ext he : a = ⟨d, dh⟩) ▸ ha
  exact if_congr iff rfl rfl

theorem Feasible.score_eq (f : Feasible x) (hh : 0 < h) (t y : Fin h) :
    score f.election (labels hh) t.val y = lpScore x t y := by
  unfold score lpScore
  apply sum_congr rfl
  intro A _
  rw [denom, f.hits_eq hh t]
  rfl

theorem Feasible.gain_ge (f : Feasible x) (hh : 0 < h) (t : ℕ) (ht : t < h) :
    1 ≤ gain f.election (labels hh) t := by
  let u : Fin h := ⟨t, ht⟩
  change 1 ≤ score f.election (labels hh) u.val (labels hh u.val)
  rw [label_eq, f.score_eq hh]
  exact f.threshold u

theorem labels_available (hh : 0 < h) (t y : Fin h) :
    Available (labels hh) t.val y ↔ t ≤ y := by
  constructor
  · intro av
    exact le_of_not_gt fun lt => av y.val lt (label_eq hh y)
  · intro le d hd eq
    have dh := hd.trans t.isLt
    have val := congrArg Fin.val eq
    change d % h = y.val at val
    rw [Nat.mod_eq_of_lt dh] at val
    exact (hd.trans_le le).ne val

theorem Feasible.legal (f : Feasible x) (hh : 0 < h) :
    Legal f.election (labels hh) h := by
  constructor
  · exact lt_of_lt_of_le zero_lt_one ((f.gain_ge hh 0 hh).trans (gain_le_mass _ _ _))
  · exact hh
  · intro t ht
    let u : Fin h := ⟨t, ht⟩
    change Available (labels hh) u.val (labels hh u.val)
    rw [label_eq, labels_available]
  · intro t ht y av
    let u : Fin h := ⟨t, ht⟩
    have le := (labels_available hh u y).mp av
    change score f.election (labels hh) u.val y ≤
      score f.election (labels hh) u.val (labels hh u.val)
    rw [label_eq, f.score_eq hh, f.score_eq hh]
    exact le.eq_or_lt.elim (fun e => by rw [e]) (f.later u y)

theorem threshold_bound (hh : 0 < h) (f : Feasible x) :
    3 * (h : ℝ) ≤ 13 * ∑ A, x A := by
  have hi := uniform (f.legal hh)
  rw [f.mass_eq] at hi
  have lo := mul_le_mul_of_nonneg_left (f.gain_ge hh (h-1) (by omega)) (Nat.cast_nonneg (α := ℝ) h)
  linarith only [lo, hi]

def masses (h : ℕ) : Set ℝ := {v | ∃ x : Finset (Fin h) → ℝ, Feasible x ∧ v = ∑ A, x A}

def alpha (h : ℕ) : ℝ := sInf (masses h)

def unanimous (h : ℕ) (A : Finset (Fin h)) : ℝ := if A = univ then h else 0

theorem unanimous_score (t y : Fin h) :
    lpScore (unanimous h) t y = (h : ℝ) / (1 + t.val) := by
  have he : earlier univ t = t.val := by
    have all : (range t.val).filter (fun d => ∃ a ∈ (univ : Finset (Fin h)), a.val = d) =
        range t.val := by
      apply filter_true_of_mem
      intro d hd
      exact ⟨⟨d, (mem_range.mp hd).trans t.isLt⟩, mem_univ _, rfl⟩
    rw [earlier, all, card_range]
  unfold lpScore
  rw [sum_eq_single_of_mem univ (mem_univ _)]
  · simp [unanimous, he]
  · intro A _ ne
    simp [unanimous, ne]

theorem unanimous_feasible (hh : 0 < h) : Feasible (unanimous h) := by
  constructor
  · have ne : (∅ : Finset (Fin h)) ≠ univ := by
      intro eq
      have hm := mem_univ (⟨0, hh⟩ : Fin h)
      rw [← eq] at hm
      exact notMem_empty _ hm
    simp [unanimous, ne]
  · intro A
    unfold unanimous
    split <;> positivity
  · intro t
    rw [unanimous_score, le_div_iff₀ (by positivity : 0 < (1 : ℝ) + t.val), one_mul]
    exact_mod_cast (show 1 + t.val ≤ h by omega)
  · intro t y _
    rw [unanimous_score, unanimous_score]

theorem masses_nonempty (hh : 0 < h) : (masses h).Nonempty :=
  ⟨_, unanimous h, unanimous_feasible hh, rfl⟩

theorem masses_bddBelow (h : ℕ) : BddBelow (masses h) := by
  refine ⟨0, ?_⟩
  rintro v ⟨x, f, rfl⟩
  exact sum_nonneg fun A _ => f.nonneg A

theorem alpha_ratio (hh : 0 < h) : (3 : ℝ)/13 ≤ alpha h / h := by
  rw [le_div_iff₀ (by positivity : 0 < (h : ℝ))]
  apply le_csInf (masses_nonempty hh)
  rintro v ⟨x, f, rfl⟩
  linarith only [threshold_bound hh f]

theorem not_tendsto_zero : ¬ Tendsto (fun h : ℕ => alpha h / h) atTop (𝓝 0) := by
  intro lim
  have bad : (3 : ℝ)/13 ≤ 0 :=
    ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun _ hh => alpha_ratio hh)
  norm_num at bad

end Aporilume.SeqPAV
