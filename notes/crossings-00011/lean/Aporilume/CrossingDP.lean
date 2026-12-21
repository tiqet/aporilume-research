module

public import Aporilume.CrossingMargins

/-! Section 7: exact suffix dominance. A layer consists of all candidates
at one fixed key. Scores are switch counts or prior maximum residuals.
This formalizes pruning, not the implementation or its time bound. -/
@[expose] public section
namespace Aporilume.Crossing.DP
open Finset

/-- A nonempty bucket keeps just its attained minimum. Empty buckets are unreachable. -/
theorem keep_min (scores : Finset ℕ) (s : scores.Nonempty) (accept : ℕ → Prop)
    (down : ∀ i j, i ≤ j → accept j → accept i) :
    (∃ i ∈ scores, accept i) ↔ accept (scores.min' s) := by
  constructor
  · rintro ⟨i,m,a⟩; exact down _ _ (scores.min'_le i m) a
  · exact fun a => ⟨_,scores.min'_mem s,a⟩

structure HardInput where
  w : ℕ
  g : ℕ
  ea : ℕ
  eb : ℕ
  delta : ℕ
  cap : ℕ
  single : ℕ → Bool
  nontriple : ℕ → ℕ

structure Key where
  j : ℕ
  side : Bool
  x : ℕ
  y : ℕ
  z : ℕ

/-- One-based columns. True denotes a switch, false a stay. -/
def advance (d : HardInput) (k : Key) (turn : Bool) : Key :=
  let j := k.j + 1 + if turn then d.g else 0
  let side := if turn then !k.side else k.side
  ⟨j,side,min d.ea (k.x + if side && d.single j then 1 else 0),
    min d.eb (k.y + if !side && d.single j then 1 else 0),
    k.z + ∑ i ∈ Ico (k.j+1) j, d.nontriple i⟩

def hard (d : HardInput) (k : Key) (switches : ℕ) : List Bool → Prop
  | [] => k.j = d.w ∧ k.x = d.ea ∧ k.y = d.eb ∧ k.z ≤ d.delta ∧ switches ≤ d.cap
  | t :: ts => k.j < d.w ∧ k.z ≤ d.delta ∧ hard d (advance d k t) (switches + if t then 1 else 0) ts

theorem hard_min (d : HardInput) (k : Key) (suffix : List Bool) (scores : Finset ℕ)
    (s : scores.Nonempty) : (∃ i ∈ scores, hard d k i suffix) ↔ hard d k (scores.min' s) suffix := by
  apply keep_min scores s (fun i => hard d k i suffix)
  induction suffix generalizing k with
  | nil => simp only [hard]; intro i j le a; exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,le.trans a.2.2.2.2⟩
  | cons t ts ih =>
    intro i j le a; rw [hard] at a ⊢
    exact ⟨a.1,a.2.1,ih _ _ _ (Nat.add_le_add_right le _) a.2.2⟩

/-- Row options after the local length, support and singleton tests.
Each option specifies its new prefix length and residual. -/
abbrev Row := ℕ → ℕ → ℕ → Prop

def mono (w B j prior : ℕ) : List Row → Prop
  | [] => j = w
  | row :: rest => ∃ k x, row j k x ∧ prior+x ≤ B ∧ mono w B k (max prior x) rest

theorem mono_min (w B j : ℕ) (suffix : List Row) (scores : Finset ℕ) (s : scores.Nonempty) :
    (∃ i ∈ scores, mono w B j i suffix) ↔ mono w B j (scores.min' s) suffix := by
  apply keep_min scores s (fun i => mono w B j i suffix)
  induction suffix generalizing j with
  | nil => simp [mono]
  | cons row rest ih =>
    intro a b le ok
    rw [mono] at ok ⊢
    obtain ⟨k,x,m,c,r⟩ := ok
    exact ⟨k,x,m,by omega,ih k (max a x) (max b x) (by omega) r⟩

/-- A pair test against a prior maximum is equivalent to all prior pair tests.
The local bound is needed only for the empty prefix, whose maximum is zero. -/
theorem maximum_test (B x : ℕ) (hx : x ≤ B) (prior : List ℕ) :
    prior.foldr max 0 + x ≤ B ↔ ∀ y ∈ prior, y + x ≤ B := by
  induction prior with
  | nil => simp [hx]
  | cons y ys ih =>
    simp only [List.foldr,List.mem_cons,forall_eq_or_imp,← ih]; omega

/-- Uncompressed reference semantics: remember every residual. -/
def allPairs (w B j : ℕ) (prior : List ℕ) : List Row → Prop
  | [] => j = w
  | row :: rest => ∃ k x, row j k x ∧ (∀ y ∈ prior, y+x ≤ B) ∧ allPairs w B k (x::prior) rest

theorem mono_exact (w B j : ℕ) (prior : List ℕ) (suffix : List Row)
    (localBound : ∀ row ∈ suffix, ∀ i k x, row i k x → x ≤ B) :
    mono w B j (prior.foldr max 0) suffix ↔ allPairs w B j prior suffix := by
  induction suffix generalizing j prior with
  | nil => rfl
  | cons row rest ih =>
    have tail := ih (localBound := fun r m => localBound r (List.mem_cons_of_mem _ m))
    rw [mono,allPairs]
    apply exists_congr; intro k; apply exists_congr; intro x
    apply and_congr_right; intro m
    rw [maximum_test B x (localBound row (by simp) _ _ _ m),max_comm]
    exact and_congr_right fun _ => tail k (x::prior)

/-- Saturating after each update preserves the final lower-quota test. -/
theorem capped (target initial : ℕ) (increments : List ℕ) :
    increments.foldl (fun x n => min target (x+n)) (min target initial) =
    min target (initial + increments.sum) := by
  induction increments generalizing initial with
  | nil => simp
  | cons n rest ih =>
    rw [List.foldl_cons,show min target (min target initial+n) = min target (initial+n) by omega,
      ih,List.sum_cons,Nat.add_assoc]

#print axioms mono_exact
#print axioms capped
#print axioms hard_min
#print axioms mono_min
#print axioms maximum_test
end Aporilume.Crossing.DP
