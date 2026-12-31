import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Note 00014, fixed-base checks

Nothing from `Aporilume` is imported here. Differences from the implementation are deliberate:
a run is a finite tuple `c : Fin (n+1) → C`, so there is no unused tail, no `h - 1` and no zero
length. Both suprema range over elections on `Fin v` voters and `Fin k` candidates. The
unrestricted set has no cap clause at all. `H` is indexed from one.
-/

open Finset Filter Topology

namespace Verify

variable {V C : Type*} [Fintype V] [DecidableEq C] {n : ℕ}

/-- Hits of voter `i` strictly before (zero-based) step `s`. -/
def before (A : V → Finset C) (c : Fin (n+1) → C) (s : ℕ) (i : V) : ℕ :=
  (univ.filter fun u : Fin (n+1) => u.val < s ∧ c u ∈ A i).card

/-- Hits of voter `i` on the whole prefix. Approvals outside the prefix do not count. -/
def total (A : V → Finset C) (c : Fin (n+1) → C) (i : V) : ℕ := (univ.filter fun u : Fin (n+1) => c u ∈ A i).card

/-- Definition 1.1. After `s` hits a voter of weight `w` gives `w/(1+s)`. -/
noncomputable def score (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) (s : ℕ) (x : C) : ℝ :=
  ∑ i, if x ∈ A i then w i / (1 + (before A c s i : ℝ)) else 0

/-- Definition 1.1. Distinct winners, each of maximum score among **all** remaining names. -/
def Greedy (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) : Prop :=
  Function.Injective c ∧ ∀ s : Fin (n+1), ∀ x : C, (∀ u : Fin (n+1), u < s → c u ≠ x) →
    score A w c s x ≤ score A w c s (c s)

/-- Real nonnegative weights of positive total and a legal run. -/
structure Run (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  positive : 0 < ∑ i, w i
  greedy : Greedy A w c

/-- `h m_h / V` with `h = n+1`. -/
noncomputable def ratio (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) : ℝ :=
  ((n+1 : ℕ) : ℝ) * score A w c n (c (Fin.last n)) / ∑ i, w i

def CapAt (r : ℕ) (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) : Prop :=
  ∀ i, 0 < w i → total A c i ≤ r

def ratios (r : ℕ) : Set ℝ :=
  {q | ∃ (v k n : ℕ) (A : Fin v → Finset (Fin k)) (w : Fin v → ℝ) (c : Fin (n+1) → Fin k),
    Run A w c ∧ CapAt r A w c ∧ ratio A w c = q}

/-- No cap clause. -/
def allRatios : Set ℝ :=
  {q | ∃ (v k n : ℕ) (A : Fin v → Finset (Fin k)) (w : Fin v → ℝ) (c : Fin (n+1) → Fin k),
    Run A w c ∧ ratio A w c = q}

noncomputable def CC (r : ℕ) : ℝ := sSup (ratios r)
noncomputable def Cstar : ℝ := sSup allRatios

/-- `H_n = 1/1 + ... + 1/n`, with `H_0 = 0`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, 1 / (j : ℝ)

/-- `1 - 3 * 4^(-m)`. -/
noncomputable def fac (m : ℕ) : ℝ := 1 - 3 * ((4:ℝ)^m)⁻¹

/-- Supremum bounds, with the facts that make the real suprema meaningful. -/
def Lemma21 : Prop := IsLUB allRatios Cstar ∧ Cstar ≤ 13/3 ∧
  ∀ r, 1 ≤ r → IsLUB (ratios r) (CC r) ∧ 1 ≤ CC r ∧ CC r ≤ Cstar

/-- The finite conversion behind the fixed-base bound, election by election, any finite types. -/
def Conversion (hyp : ℕ → ℕ → Prop) : Prop :=
  ∀ r m : ℕ, 1 ≤ r → 2 ≤ m → hyp r m →
    ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq C] (n : ℕ)
      (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C),
      Run A w c → CapAt r A w c → 0 < ratio A w c →
      ∃ (v k n' : ℕ) (A' : Fin v → Finset (Fin k)) (w' : Fin v → ℝ) (c' : Fin (n'+1) → Fin k),
        Run A' w' c' ∧ CapAt m A' w' c' ∧ ratio A w c / fac m ≤ ratio A' w' c'

/-- the fixed-base bound, all four relations, under a chosen hypothesis on `r` and `m`. -/
def Theorem12 (hyp : ℕ → ℕ → Prop) : Prop :=
  ∀ r m : ℕ, 1 ≤ r → 2 ≤ m → hyp r m →
    CC m ≤ Cstar ∧ CC r / fac m ≤ CC m ∧ CC r < CC r / fac m ∧
      3 / ((4:ℝ)^m - 3) ≤ Cstar - CC r

/-- Stronger harmonic hypothesis. -/
def hypR (r m : ℕ) : Prop := 4 * (r:ℝ) * H r ≤ H (m-1)
/-- Fixed-base hypothesis. -/
def hypS (r m : ℕ) : Prop := 4 * (r:ℝ) ≤ H (m-1)

/-- Every cap has an eligible larger cap. -/
def Eligible (hyp : ℕ → ℕ → Prop) : Prop := ∀ r, 1 ≤ r → ∃ m, 2 ≤ m ∧ hyp r m

def Separation : Prop := ∀ r, 1 ≤ r → CC r < Cstar

/-- Finite nonattainment. -/
def NonAttained : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq C] (n : ℕ)
    (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C), Run A w c → ratio A w c < Cstar

/-- Largest hit count among positive-weight voters. -/
noncomputable def largest (A : V → Finset C) (w : V → ℝ) (c : Fin (n+1) → C) : ℕ :=
  ({i | 0 < w i} : Finset V).sup (total A c)

/-- Maximum hit count as a limit. Types and lengths vary with the index. -/
def SequenceClaim : Prop :=
  ∀ (V C : ℕ → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]
    (n : ℕ → ℕ) (A : ∀ a, V a → Finset (C a)) (w : ∀ a, V a → ℝ)
    (c : ∀ a, Fin (n a + 1) → C a), (∀ a, Run (A a) (w a) (c a)) →
    Tendsto (fun a => ratio (A a) (w a) (c a)) atTop (𝓝 Cstar) →
    Tendsto (fun a => largest (A a) (w a) (c a)) atTop atTop

/-- Convergence of capped suprema. -/
def Increasing : Prop :=
  (∀ r s, 1 ≤ r → r ≤ s → CC r ≤ CC s) ∧ Tendsto CC atTop (𝓝 Cstar)

end Verify
