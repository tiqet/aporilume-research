import Aporilume.SeqPAV.CapModel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-!
Expected statements for finite Q1, using CapModel.
Q1 is not imported. Positions and bands start at 0.
Paper band i (1 ≤ i ≤ k) is band i-1 here, the suffix is band k, so 1/i becomes 1/(i+1).
All widths and G depend on the winning scores `P` only, never on a chosen population.
-/

open Finset Aporilume.SeqPAV Aporilume.SeqPAV.Cap
noncomputable section
namespace QOne

/-- Sum of the first `n` winning scores. -/
def S (P : ℕ → ℝ) (n : ℕ) : ℝ := ∑ s ∈ range n, P s

section
variable (P : ℕ → ℝ) (c : ℕ → ℕ) (k t h : ℕ)

/-- Band sums `D 0, ..., D (k-1)`, then the suffix sum divided by `t` (not by its length). -/
def D (i : ℕ) : ℝ := if i < k then S P (c (i+1)) - S P (c i) else (S P h - S P (c k)) / t

/-- Actual finite cuts. No growth, no strictness, no lower bound on the first width. -/
def Cuts : Prop := c 0 = 0 ∧ (∀ i < k, c i < c (i+1)) ∧ c k + t ≤ h ∧ ∀ i < k, D P c k t h i ≤ D P c k t h (i+1)

def InBand (i s : ℕ) : Prop := c i ≤ s ∧ s < if i < k then c (i+1) else h

def theta (i : ℕ) : ℝ := D P c k t h 0 / (i+1) * (1 / D P c k t h i - 1 / D P c k t h (i+1))
def Theta (i : ℕ) : ℝ := ∑ l ∈ Ico i k, theta P c k t h l
def L : ℝ := ∑ i ∈ range k, S P (c (i+1)) / (i+1) * (1 / D P c k t h i - 1 / D P c k t h (i+1))
def M : ℝ := S P h / D P c k t h 0
def G (r : ℕ) (U : ℝ) : ℝ :=
  (L P c k t h / r + t / (((k+t : ℕ) : ℝ) * U) - 1) / (M P c k t h + 1 - L P c k t h / r)

/-- One name from each head band and a `t`-subset of the suffix. -/
def tuples : Finset ((Fin k → ℕ) × Finset ℕ) :=
  Fintype.piFinset (fun i : Fin k => Ico (c i) (c (i+1))) ×ˢ powersetCard t (Ico (c k) h)
def ballot (z : (Fin k → ℕ) × Finset ℕ) : Finset ℕ := univ.image z.1 ∪ z.2
def wt (z : (Fin k → ℕ) × Finset ℕ) : ℝ :=
  D P c k t h 0 * (∏ i : Fin k, P (z.1 i) / D P c k t h i) / (h - c k).choose t
/-- Scores of the whole added population. One object, used in every comparison below. -/
def law : Mat := fun s u => ∑ z ∈ tuples c k t h, wt P c k t h z * unitScore (ballot k z) s u
end

/-- A cap-`r` population on a prescribed legal order with last score 1. -/
structure Normal (h r : ℕ) (V : ℝ) (p : Mat) : Prop where
  pop : Pop h r V p
  ord : Ordered h p
  pos : 0 < h
  last : p (h-1) (h-1) = 1

/-- Checkpoint 1. -/
def Repair : Prop := ∀ (h r k t : ℕ) (V : ℝ) (p : Mat) (c : ℕ → ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t → Normal h r V p →
  let P := fun s => p s s
  let κ := D P c k t h 0
  let g := law P c k t h
  Cuts P c k t h →
    0 < κ ∧
    (∀ z ∈ tuples c k t h, 0 ≤ wt P c k t h z ∧ ballot k z ⊆ range h ∧ (ballot k z).card = k+t) ∧
    ∑ z ∈ tuples c k t h, wt P c k t h z = κ ∧
    Pop h (k+t) κ g ∧
    (∀ i < k, ∀ s, InBand c k h i s → g s s = κ * P s / ((i+1) * D P c k t h i)) ∧
    (∀ i < k, ∀ j ≤ k, ∀ s u, InBand c k h i s → InBand c k h j u → s ≤ u →
      g s u ≤ κ * P s / ((i+1) * D P c k t h j)) ∧
    (∀ s u v, c k ≤ s → s ≤ u → u < h → s ≤ v → v < h → g s u = g s v) ∧
    g (h-1) (h-1) = κ * t / ((k+t : ℕ) * ((h - c k : ℕ) : ℝ))

/-- Checkpoint 2. Nothing is said about the order of `q` alone. -/
def Removal : Prop := ∀ (h r k t : ℕ) (V : ℝ) (p : Mat) (c : ℕ → ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t → r < k+t → Normal h r V p →
  let P := fun s => p s s
  let κ := D P c k t h 0
  let g := law P c k t h
  let ℓ := L P c k t h
  Cuts P c k t h →
    (∀ i < k, 0 ≤ theta P c k t h i) ∧
    Theta P c k t h 0 ≤ 1 - κ / D P c k t h k ∧ Theta P c k t h 0 < 1 ∧
    ∃ W q, Pop h r W q ∧ W ≤ V - κ * ℓ / r ∧
      (∀ i ≤ k, ∀ s, InBand c k h i s → q s s = (1 - Theta P c k t h i) * P s) ∧
      (∀ j ≤ k, ∀ s u, s ≤ u → InBand c k h j u → q s u ≤ (1 - Theta P c k t h j) * p s u) ∧
      Pop h (k+t) (W+κ) (q+g) ∧ Ordered h (q+g) ∧
      0 < κ ∧ κ ≤ W+κ ∧ W+κ ≤ V + (1 - ℓ/r) * κ ∧
      (q+g) (h-1) (h-1) = 1 + κ * t / ((k+t : ℕ) * ((h - c k : ℕ) : ℝ))

/-- Checkpoint 3, arithmetic. `b = 1 - L/r` may have either sign. -/
def Factor : Prop := ∀ a b x M : ℝ, b < a → 1 ≤ x*M → 0 < 1+b*x → 0 < M+b → 0 < x →
  1 + (a-b)/(M+b) ≤ (1+a*x)/(1+b*x)

/-- Checkpoint 3 on a normalized order. The second conjunct is the denominator. -/
def Ordinal : Prop := ∀ (h r k t : ℕ) (V U : ℝ) (p : Mat) (c : ℕ → ℕ), 1 ≤ r → 1 ≤ k → 1 ≤ t → r < k+t →
  Cr r ≤ U → U ≤ 2 → Normal h r V p →
  let P := fun s => p s s
  Cuts P c k t h →
    0 < V ∧ (h:ℝ)/V ≤ U ∧ 0 < M P c k t h + 1 - L P c k t h / r ∧
    ∃ x, Att (k+t) x ∧ (h:ℝ)/V * (1 + G P c k t h r U) ≤ x ∧ (h:ℝ)/V ≤ x

/-- Winning scores of `N` interleaved copies, divided by the last one. -/
def profile {I C : Type*} [Fintype I] [DecidableEq C] (E : Election I C) (w : ℕ → C) (h N s : ℕ) : ℝ :=
  gain E w (s/N) / gain E w (h-1)

/-- Checkpoint 3 from an arbitrary legal election: any ties, zero weights, blank and outside
approvals. The left side is the original ratio. No population occurs in the statement. -/
def Guarantee.{u, v} : Prop := ∀ (I : Type u) (C : Type v) [Fintype I] [DecidableEq C]
  (E : Election I C) (w : ℕ → C) (h r : ℕ), 1 ≤ r → Legal E w h → capped r E w h → 0 < ratio E w h →
  ∀ (N k t : ℕ) (U : ℝ) (c : ℕ → ℕ), 1 ≤ N → 1 ≤ k → 1 ≤ t → r < k+t → Cr r ≤ U → U ≤ 2 →
    Cuts (profile E w h N) c k t (h*N) →
    0 < M (profile E w h N) c k t (h*N) + 1 - L (profile E w h N) c k t (h*N) / r ∧
    ∃ x, Att (k+t) x ∧ ratio E w h * (1 + G (profile E w h N) c k t (h*N) r U) ≤ x ∧ ratio E w h ≤ x

/-- `U = 2` is always a valid choice, so the hypotheses on `U` can be met. -/
def TwoValid : Prop := ∀ r, 1 ≤ r → 1 ≤ Cr r ∧ Cr r ≤ 2

/-! Controls on five unit singletons, cuts (0,1), t = 2, widths (1,2), theta = 1/2. -/

def rest (a : ℝ) : Mat := fun s u => (if u = 0 then a else 1) * unitScore {u} s u
def pairs : Mat := fun s u => 1/2 * unitScore {0,1,2} s u + 1/2 * unitScore {0,3,4} s u
def fair : Mat := fun s u => ∑ T ∈ powersetCard 2 (Ico 1 5), 1/6 * unitScore (insert 0 T) s u
def one5 (i : ℕ) : ℕ := if i = 0 then 0 else 1

/-- Correct inclusion probabilities do not suffice, the uniform law does, the input is illegal
after removal alone, and `R` instead of `R/t` (theta = 3/4) breaks step 0. -/
def Controls : Prop :=
  D (fun _ => 1) one5 1 2 5 0 = 1 ∧ D (fun _ => 1) one5 1 2 5 1 = 2 ∧ theta (fun _ => 1) one5 1 2 5 0 = 1/2 ∧
  Pop 5 3 1 pairs ∧ (∀ u < 5, pairs 0 u = fair 0 u) ∧
  (rest (1/2) + pairs) 2 2 = 7/6 ∧ (rest (1/2) + pairs) 2 3 = 5/4 ∧ ¬ Ordered 5 (rest (1/2) + pairs) ∧
  Ordered 5 (rest (1/2) + fair) ∧ ¬ Ordered 5 (rest (1/2)) ∧
  (rest (1/4) + fair) 0 0 = 5/4 ∧ (rest (1/4) + fair) 0 1 = 3/2 ∧ ¬ Ordered 5 (rest (1/4) + fair)

/-- Sixteen unit singletons, cuts (0,1,4), t = 1: `L = 7/6 > 1 = r`, the mass falls and `G > 0`.
Cuts (0,1), h = 2: equal widths, `L = 0`, k = t = n = 1. The hypotheses are not vacuous. -/
def cut16 (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 1 else 4
def Examples : Prop :=
  Cuts (fun _ => 1) cut16 2 1 16 ∧ L (fun _ => 1) cut16 2 1 16 = 7/6 ∧
  G (fun _ => 1) cut16 2 1 16 1 1 = 3/95 ∧ G (fun _ => 1) cut16 2 1 16 1 2 = 2/95 ∧
  Cuts (fun _ => 1) one5 1 1 2 ∧ L (fun _ => 1) one5 1 1 2 = 0 ∧ G (fun _ => 1) one5 1 1 2 1 2 = -1/4

end QOne
