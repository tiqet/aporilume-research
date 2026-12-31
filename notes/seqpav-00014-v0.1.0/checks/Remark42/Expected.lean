import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
Expected statements for the variable base in Proposition 4.1, written from the manuscript.
Nothing here imports the project. A run is a list of winners, newest first.
It has no tail, no index arithmetic and no cap clause in the unrestricted set.
-/

open Finset
open scoped Classical
noncomputable section
namespace Remark42

structure Vote (I C : Type*) where
  ok : I → C → Prop
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i

section
variable {I C : Type*} [Fintype I] (E : Vote I C)

def total : ℝ := ∑ i, E.w i

/-- Hits of voter `i` among the winners in `l`. -/
def past (i : I) : List C → ℕ
  | [] => 0
  | x :: l => past i l + if E.ok i x then 1 else 0

/-- Total contribution to `x` once the winners in `l` are elected. -/
def value (l : List C) (x : C) : ℝ := ∑ i, if E.ok i x then E.w i / (1 + (past E i l : ℝ)) else 0

/-- Definition 1.1. Any remaining candidate of maximum score may be elected. -/
inductive Run : List C → Prop
  | start : Run []
  | elect {l : List C} {x : C} (run : Run l) (new : x ∉ l)
      (best : ∀ y, y ∉ l → value E l y ≤ value E l x) : Run (x :: l)

def lastScore : List C → ℝ
  | [] => 0
  | x :: l => value E l x

def rat (l : List C) : ℝ := l.length * lastScore E l / total E

/-- Only positive-weight voters and only winners in the prefix count. -/
def Obeys (r : ℕ) (l : List C) : Prop := ∀ i, 0 < E.w i → past E i l ≤ r

def Good (l : List C) : Prop := 0 < total E ∧ l ≠ [] ∧ Run E l
end

/-- Ratios of finite elections with voters `Fin v` and candidates `Fin k` under cap `r`. -/
def Val (r : ℕ) : Set ℝ := {q | ∃ (v k : ℕ) (E : Vote (Fin v) (Fin k)) (l : List (Fin k)),
  Good E l ∧ Obeys E r l ∧ rat E l = q}

/-- The same without a cap. -/
def ValAll : Set ℝ := {q | ∃ (v k : ℕ) (E : Vote (Fin v) (Fin k)) (l : List (Fin k)),
  Good E l ∧ rat E l = q}

def S (r : ℕ) : ℝ := sSup (Val r)
def SAll : ℝ := sSup ValAll

def Hn (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, 1 / (j : ℝ)

def eps (r m B : ℕ) : ℝ := Hn (m - 1) * ((B : ℝ) - 3) / (r * ((B : ℝ) - 2)) - 1
def del (r m B : ℕ) : ℝ := eps r m B * (((B : ℝ) - 1) / (B : ℝ) ^ m)

/-- The hypotheses of the proposition on `r`, `m`, and on `B`. -/
def Base (r m : ℕ) : Prop := 1 ≤ r ∧ 2 ≤ m ∧ (r : ℝ) < Hn (m - 1)
def Fits (r m B : ℕ) : Prop := 3 < B ∧ Hn (m - 1) / (Hn (m - 1) - r) < (B : ℝ) - 2

/-- 1a. `m > r`, and a suitable `B` exists before any election is named. -/
def Choice : Prop := ∀ r m, Base r m → r < m ∧ ∃ B, Fits r m B

/-- 1b. For every suitable `B`. -/
def Range : Prop := ∀ r m B, Base r m → Fits r m B →
  0 < eps r m B ∧ 0 < del r m B ∧ del r m B < 1

/-- 2. The finite conversion, for any finite voter set and any candidate type. -/
def Conversion.{u, v} : Prop := ∀ r m B, Base r m → Fits r m B →
  ∀ (I : Type u) (C : Type v) [Fintype I] (E : Vote I C) (l : List C),
    Good E l → Obeys E r l → 0 < rat E l → ∃ q ∈ Val m, rat E l / (1 - del r m B) ≤ q

/-- 3a. The suprema are genuine least upper bounds, so `sSup` has no junk value. -/
def Genuine : Prop := (∀ r, 1 ≤ r → IsLUB (Val r) (S r) ∧ 1 ≤ S r) ∧ IsLUB ValAll SAll

/-- 3b. The displayed bound. -/
def Bound : Prop := ∀ r m B, Base r m → Fits r m B →
  S r < S r / (1 - del r m B) ∧ S r / (1 - del r m B) ≤ S m ∧ S m ≤ SAll

/-- 3c. No `B` in the statement. -/
def Strict : Prop := ∀ r m, Base r m → S r < S m

/-- 4. The numerical case. -/
def Example : Prop := Hn 4 = 25 / 12 ∧ Base 2 5 ∧ Fits 2 5 28 ∧ eps 2 5 28 = 1 / 624 ∧
  del 2 5 28 = 9 / 3579756544 ∧ S 2 / (1 - 9 / 3579756544) ≤ S 5 ∧ S 2 < S 5

/-- 5. `B = 4` with `H ≥ 4r` gives back at least the fixed-base result. -/
def Recover : Prop := ∀ r m : ℕ, 1 ≤ r → 2 ≤ m → 4 * (r : ℝ) ≤ Hn (m - 1) →
  Base r m ∧ Fits r m 4 ∧ 1 ≤ eps r m 4 ∧ 3 / (4 : ℝ) ^ m ≤ del r m 4 ∧
  S r / (1 - 3 / (4 : ℝ) ^ m) ≤ S r / (1 - del r m 4)

/-- 6. Boundaries. The hypothesis is strict and so is the choice of `B`. -/
def Edges : Prop := Hn 1 = 1 ∧ ¬ Base 1 2 ∧ (∀ B, 3 < B → eps 1 2 B < 0) ∧
  Base 2 5 ∧ ¬ Fits 2 5 27 ∧ eps 2 5 27 = 0 ∧ del 2 5 27 = 0

end Remark42
