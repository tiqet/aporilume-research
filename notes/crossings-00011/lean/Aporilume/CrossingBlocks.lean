module

public import Aporilume.CrossingGaps

/-! Prefix-count representation of consecutive row blocks, §6. -/
@[expose] public section
namespace Aporilume.Crossing.Blocks
open Finset
variable {h : ℕ}
abbrev Lengths (h : ℕ) := Fin h → ℕ

def start (b : Lengths h) (i : Fin h) := ∑ j : Fin h, if j < i then b j else 0
def used (f : ℕ → ℕ) (b : Lengths h) (i : Fin h) := f (start b i + b i) - f (start b i)
def UnitStep (f : ℕ → ℕ) := ∀ n, f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 1

theorem span {f : ℕ → ℕ} (u : UnitStep f) (n k : ℕ) : f n ≤ f (n+k) ∧ f (n+k) ≤ f n+k := by
  induction k with
  | zero => simp
  | succ k ih => have := u (n+k); rw [← Nat.add_assoc]; omega

theorem bounded {f : ℕ → ℕ} (u : UnitStep f) (b : Lengths h) (i : Fin h) : used f b i ≤ b i := by
  unfold used; have := span u (start b i) (b i); omega

theorem telescope {f : ℕ → ℕ} (u : UnitStep f) (b : Lengths h) :
    ∑ i, used f b i = f (∑ i, b i) - f 0 := by
  let B (n : ℕ) := ∑ i : Fin h, if i.val < n then b i else 0
  let F (n : ℕ) := ∑ i : Fin h, if i.val < n then used f b i else 0
  have step (v : Lengths h) (n : ℕ) (hn : n < h) :
      (∑ i : Fin h, if i.val < n+1 then v i else 0) =
      (∑ i : Fin h, if i.val < n then v i else 0) + v ⟨n,hn⟩ := by
    conv => rhs; rhs; rw [← sum_ite_eq' univ (⟨n,hn⟩ : Fin h) v |>.trans (ite_eq_left_iff.mpr (by simp))]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : i = ⟨n,hn⟩
    · subst i; simp
    · have diff : i.val ≠ n := fun e => a (Fin.ext e)
      rw [ite_eq_right a]; split <;> split <;> omega
  have all (n : ℕ) (hn : n ≤ h) : F n + f 0 = f (B n) := by
    induction n with
    | zero => simp [F,B]
    | succ n ih =>
      have hn' : n < h := hn
      have prev := ih hn'.le
      have z := (span u (B n) (b ⟨n,hn'⟩)).1
      change F n + f 0 = f (start b ⟨n,hn'⟩) at prev
      unfold F B
      rw [step _ n hn',step _ n hn']
      change F n + used f b ⟨n,hn'⟩ + f 0 = f (B n + b ⟨n,hn'⟩)
      change F n + f 0 = f (B n) at prev
      change F n + (f (B n+b ⟨n,hn'⟩) - f (B n)) + f 0 = _
      omega
  have t := all h le_rfl
  simp [B,F] at t
  omega

def move (b : Lengths h) (a j i : Fin h) := b i + (if i = a then 1 else 0) - (if i = j then 1 else 0)

theorem move_balance (b : Lengths h) (a j : Fin h) (pos : 0 < b j) (Q : Fin h → Prop)
    [DecidablePred Q] :
    (∑ i, if Q i then move b a j i else 0) + (if Q j then 1 else 0) =
    (∑ i, if Q i then b i else 0) + (if Q a then 1 else 0) := by
  have delta (x : Fin h) : (∑ i : Fin h, if i = x then (if Q i then 1 else 0) else 0) =
      if Q x then 1 else 0 := by simp
  rw [← delta j, ← delta a,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold move
  by_cases e : i = j
  · subst i; split <;> simp_all; omega
  · by_cases q : Q i <;> simp [e,q]

theorem move_total (b : Lengths h) (a j : Fin h) (pos : 0 < b j) :
    ∑ i, move b a j i = ∑ i, b i := by
  simpa using move_balance b a j pos (fun _ => True)

/-- A transfer translates intervening blocks, possibly of arbitrary size. -/
theorem move_loss {f : ℕ → ℕ} (u : UnitStep f) (b : Lengths h) (a j i : Fin h) (pos : 0 < b j) :
    used f b i ≤ used f (move b a j) i + 1 ∧
    ((i = a ∨ i < min a j ∨ max a j < i) → used f b i ≤ used f (move b a j) i) := by
  have p := move_balance b a j pos (fun k => k < i)
  change start (move b a j) i + (if j < i then 1 else 0) = start b i + (if a < i then 1 else 0) at p
  let x := start b i
  let y := start (move b a j) i
  let r := x + b i
  let s := y + move b a j i
  have mono {k l : ℕ} (h : k ≤ l) : f k ≤ f l := by simpa [Nat.add_sub_of_le h] using (span u k (l-k)).1
  have small {k l : ℕ} (h : k ≤ l+1) : f k ≤ f l+1 := (mono h).trans (u l).2
  change f r - f x ≤ f s - f y + 1 ∧ (_ → f r - f x ≤ f s - f y)
  have pj : y + (if j < i then 1 else 0) = x + (if a < i then 1 else 0) := p
  have rr : r = x + b i := rfl
  have ss : s = y + (b i + (if i = a then 1 else 0) - (if i = j then 1 else 0)) := rfl
  have case1 : (y ≤ x ∧ r ≤ s+1) ∨ (y ≤ x+1 ∧ r ≤ s) := by
    split_ifs at pj ss <;> omega
  constructor
  · rcases case1 with ⟨l,m⟩|⟨l,m⟩
    · have := mono l; have := small m; omega
    · have := small l; have := mono m; omega
  · intro hfix
    simp only [lt_min_iff,max_lt_iff] at hfix
    have ok : y ≤ x ∧ r ≤ s := by split_ifs at pj ss <;> omega
    have := mono ok.1; have := mono ok.2; omega

#print axioms telescope
#print axioms move_loss
end Aporilume.Crossing.Blocks
