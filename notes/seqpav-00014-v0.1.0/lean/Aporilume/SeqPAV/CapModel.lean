module

public import Aporilume.SeqPAV.Bound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Zero-based positions. Matrices are scores on a prescribed order, not necessarily legal. -/
open Finset
@[expose] public section
noncomputable section
namespace Aporilume.SeqPAV.Cap

abbrev Mat := ℕ → ℕ → ℝ

def count (T : Finset ℕ) (n : ℕ) : ℕ := (T.filter (· < n)).card

def unitScore (T : Finset ℕ) (s t : ℕ) : ℝ :=
  if t ∈ T then 1 / (1 + (count T s : ℝ)) else 0

def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / (1 + (i : ℝ))

def K (p : Mat) (n : ℕ) : ℝ := ∑ s ∈ range n, p s s

def Ordered (h : ℕ) (p : Mat) : Prop := ∀ s t : ℕ, s ≤ t → t < h → p s t ≤ p s s

/-- Finite nonnegative combinations of nonempty ballots. -/
inductive Pop (h r : ℕ) : ℝ → Mat → Prop
  | zero : Pop h r 0 0
  | atom (T : Finset ℕ) (sub : T ⊆ range h) (ne : T.Nonempty) (cap : T.card ≤ r)
      (w : ℝ) (hw : 0 ≤ w) : Pop h r w (fun s t => w * unitScore T s t)
  | add {V W : ℝ} {p q : Mat} (a : Pop h r V p) (b : Pop h r W q) : Pop h r (V + W) (p + q)

/-- Band i occupies [cut i,cut (i+1)); i starts at zero. -/
structure Bands (p : Mat) (h m : ℕ) where
  cut : ℕ → ℕ
  start : cut 0 = 0
  finish : cut m = h
  inc : ∀ i < m, cut i < cut (i+1)
  pos : ∀ i < m, 0 < K p (cut (i+1)) - K p (cut i)
  double : ∀ i, i+1 < m → 2 * (K p (cut (i+1)) - K p (cut i)) ≤
    K p (cut (i+2)) - K p (cut (i+1))
  large : 3 / (4:ℝ)^m * K p h ≤ K p (cut 1) - K p (cut 0)

variable {h m r : ℕ} {p : Mat}

def Bands.D (b : Bands p h m) (i : ℕ) := K p (b.cut (i+1)) - K p (b.cut i)

def Bands.InBand (b : Bands p h m) (i s : ℕ) := b.cut i ≤ s ∧ s < b.cut (i+1)

def Bands.theta (b : Bands p h m) (i : ℕ) : ℝ :=
  b.D 0 / (1 + (i : ℝ)) * (1 / b.D i - 1 / b.D (i+1))

def Bands.loss (b : Bands p h m) (t : ℕ) : ℝ :=
  ∑ i ∈ range (m-1), if t < b.cut (i+1) then b.theta i else 0

def factor (m : ℕ) : ℝ := 1 - 3 / (4:ℝ)^m

variable {I C : Type*} [Fintype I] [DecidableEq C]

def ratio (E : Election I C) (c : ℕ → C) (n : ℕ) : ℝ := n * gain E c (n-1) / mass E

def capped (r : ℕ) (E : Election I C) (c : ℕ → C) (n : ℕ) : Prop :=
  ∀ i, 0 < E.weight i → hits E c i 0 n ≤ r

/-- Small witnesses; arbitrary universes enter via the ordered projection. -/
def Att (r : ℕ) (q : ℝ) : Prop :=
  ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C) (_ : DecidableEq C)
    (E : Election I C) (c : ℕ → C) (h : ℕ), Legal E c h ∧ capped r E c h ∧ ratio E c h = q

def Cr (r : ℕ) : ℝ := sSup {q | Att r q}

def star : ℝ := sSup {q | ∃ r, Att r q}

end Aporilume.SeqPAV.Cap
