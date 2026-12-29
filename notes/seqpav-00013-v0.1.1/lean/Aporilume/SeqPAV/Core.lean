module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! Weighted forward sequential PAV. Time is zero-based; only `c 0, ..., c (h-1)`
are constrained. The unused tail of `c` may repeat any choice. -/

open Finset
@[expose] public section
noncomputable section
namespace Aporilume.SeqPAV

variable {I C : Type*} [Fintype I] [DecidableEq C]

structure Election (I C : Type*) where
  approves : I → Finset C
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

variable (E : Election I C) (c : ℕ → C)

def mass : ℝ := ∑ i, E.weight i

def hits (i : I) (j b : ℕ) : ℕ :=
  ∑ d ∈ range b, if c (j + d) ∈ E.approves i then 1 else 0

def denom (i : I) (t : ℕ) : ℕ := 1 + hits E c i 0 t

def score (t : ℕ) (x : C) : ℝ :=
  ∑ i, if x ∈ E.approves i then E.weight i / (denom E c i t : ℝ) else 0

def gain (t : ℕ) : ℝ := score E c t (c t)

def Available (t : ℕ) (x : C) : Prop := ∀ u < t, c u ≠ x

structure Legal (h : ℕ) : Prop where
  positive : 0 < mass E
  length_pos : 0 < h
  fresh : ∀ t < h, Available c t (c t)
  best : ∀ t < h, ∀ x, Available c t x → score E c t x ≤ gain E c t

omit [Fintype I] in
theorem denom_pos (i : I) (t : ℕ) : 0 < (denom E c i t : ℝ) := by
  unfold denom
  positivity

omit [Fintype I] in
theorem denom_add (i : I) (j b : ℕ) :
    denom E c i (j + b) = denom E c i j + hits E c i j b := by
  simp only [denom, hits, sum_range_add, zero_add, add_assoc]

theorem score_antitone (x : C) : Antitone (fun t => score E c t x) := by
  intro j k hjk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hjk
  apply sum_le_sum
  intro i _
  split
  · apply div_le_div_of_nonneg_left (E.nonneg i) (denom_pos E c i j)
    rw [denom_add]
    exact_mod_cast Nat.le_add_right _ _
  · exact le_rfl

theorem gain_nonneg (t : ℕ) : 0 ≤ gain E c t := by
  apply sum_nonneg
  intro i _
  split
  · exact div_nonneg (E.nonneg i) (denom_pos E c i t).le
  · exact le_rfl

theorem gain_le_mass (t : ℕ) : gain E c t ≤ mass E := by
  apply sum_le_sum
  intro i _
  split
  · apply div_le_self (E.nonneg i)
    simp [denom]
  · exact E.nonneg i

variable {E c} {h : ℕ}

theorem Legal.prefix (run : Legal E c h) {k : ℕ} (hk : 0 < k) (le : k ≤ h) :
    Legal E c k :=
  ⟨run.positive, hk, fun t ht => run.fresh t (ht.trans_le le),
    fun t ht => run.best t (ht.trans_le le)⟩

theorem Legal.entry (run : Legal E c h) {j t : ℕ} (jt : j ≤ t) (th : t < h) :
    score E c j (c t) ≤ gain E c j :=
  run.best j (jt.trans_lt th) (c t) fun u hu => run.fresh t th u (hu.trans_le jt)

theorem Legal.decreasing (run : Legal E c h) {j t : ℕ} (jt : j ≤ t) (th : t < h) :
    gain E c t ≤ gain E c j :=
  (score_antitone E c (c t) jt).trans (run.entry jt th)

variable (E c)

def harmonic (a r : ℕ) : ℝ := ∑ d ∈ range r, 1 / ((a : ℝ) + d)

/-- Frozen prices at the start of the interval. -/
theorem entry_identity (j b : ℕ) :
    (∑ d ∈ range b, score E c j (c (j + d))) =
      ∑ i, E.weight i * hits E c i j b / (denom E c i j : ℝ) := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  induction b with
  | zero => simp [hits]
  | succ b ih =>
    rw [sum_range_succ, ih]
    unfold hits
    rw [sum_range_succ]
    split <;> simp [mul_add, add_div]

/-- Realized prices: only a hit consumes the next term of this voter's sum. -/
theorem gain_identity (j b : ℕ) :
    (∑ d ∈ range b, gain E c (j + d)) =
      ∑ i, E.weight i * harmonic (denom E c i j) (hits E c i j b) := by
  unfold gain score
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  induction b with
  | zero => simp [hits, harmonic]
  | succ b ih =>
    rw [sum_range_succ, ih, denom_add]
    have step : hits E c i j (b + 1) = hits E c i j b +
        if c (j + b) ∈ E.approves i then 1 else 0 := sum_range_succ _ _
    rw [step]
    split
    · simp [harmonic, sum_range_succ, mul_add, div_eq_mul_inv]
    · simp

variable {E c}

theorem Legal.entry_sum (run : Legal E c h) {j b : ℕ} (end_le : j + b ≤ h) :
    (∑ i, E.weight i * hits E c i j b / (denom E c i j : ℝ)) ≤ b * gain E c j := by
  rw [← entry_identity]
  calc
    _ ≤ ∑ _d ∈ range b, gain E c j := by
      apply sum_le_sum
      intro d hd
      exact run.entry (Nat.le_add_right _ _)
        ((Nat.add_lt_add_left (mem_range.mp hd) j).trans_le end_le)
    _ = _ := by simp

end Aporilume.SeqPAV
