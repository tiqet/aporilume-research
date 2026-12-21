module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Fintype.Prod

/-! Integral completion via tight cuts. An edge is an allowed zero cell.
No external flow theorem: resolve one free cell at a time. -/
@[expose] public section
namespace Aporilume.Crossing
open Finset
variable {R C : Type}

abbrev Cut (R C : Type) := (R → Bool) × (C → Bool)

def bit (b : Bool) : ℤ := if b then 1 else 0

def sign (e : R × C) (p : Cut R C) := bit (p.1 e.1) - bit (p.2 e.2)

def cap (E : Finset (R × C)) (p : Cut R C) := ∑ e ∈ E, max (sign e p) 0

def net (E : Finset (R × C)) (p : Cut R C) := ∑ e ∈ E, sign e p

def flip (p : Cut R C) : Cut R C := (fun i => !(p.1 i), fun j => !(p.2 j))
def both (p q : Cut R C) : Cut R C := (fun i => p.1 i && q.1 i, fun j => p.2 j && q.2 j)
def either (p q : Cut R C) : Cut R C := (fun i => p.1 i || q.1 i, fun j => p.2 j || q.2 j)

def Balanced (D : Cut R C → ℤ) := (∀ p, D (flip p) = -D p) ∧
  ∀ p q, D (both p q) + D (either p q) = D p + D q

theorem sign_balanced (e : R × C) : Balanced (sign e) := by
  constructor
  · intro p
    simp only [sign, flip]; cases p.1 e.1 <;> cases p.2 e.2 <;> decide
  · intro p q
    simp only [sign, both, either]
    cases p.1 e.1 <;> cases p.2 e.2 <;> cases q.1 e.1 <;> cases q.2 e.2 <;> decide

theorem cap_sub (E : Finset (R × C)) (p q : Cut R C) :
    cap E (both p q) + cap E (either p q) ≤ cap E p + cap E q := by
  unfold cap
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [sign, both, either]
  cases p.1 e.1 <;> cases p.2 e.2 <;> cases q.1 e.1 <;> cases q.2 e.2 <;> decide

variable [DecidableEq R] [DecidableEq C]

theorem integral (E : Finset (R × C)) (D : Cut R C → ℤ) (bal : Balanced D)
    (ok : ∀ p, D p ≤ cap E p) : ∃ X ⊆ E, ∀ p, net X p = D p := by
  induction E using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨∅, Subset.rfl, fun p => ?_⟩
    have a := ok p
    have b := ok (flip p)
    rw [bal.1] at b
    simp [net, cap] at a b ⊢
    omega
  | @insert e E he ih =>
    by_cases drop : ∀ p, D p ≤ cap E p
    · obtain ⟨X,hX,h⟩ := ih D bal drop
      exact ⟨X, hX.trans (subset_insert _ _), h⟩
    obtain ⟨p,hp⟩ := not_forall.mp drop
    have bound (z : Cut R C) : D z ≤ max (sign e z) 0 + cap E z := by
      simpa only [cap, sum_insert he] using ok z
    have sp : p.1 e.1 = true ∧ p.2 e.2 = false := by
      have := bound p
      unfold sign bit at this
      cases a : p.1 e.1 <;> cases b : p.2 e.2 <;> simp [a,b] at this ⊢ <;> omega
    have keep (q : Cut R C) : D q - sign e q ≤ cap E q := by
      have hq := bound q
      by_cases good : 0 ≤ sign e q
      · omega
      have sq : q.1 e.1 = false ∧ q.2 e.2 = true := by
        unfold sign bit at good
        cases a : q.1 e.1 <;> cases b : q.2 e.2 <;> simp [a,b] at good ⊢
      have a := bound (both p q)
      have b := bound (either p q)
      have c := cap_sub E p q
      have d := bal.2 p q
      have f : sign e (both p q) = 0 := by simp [sign,both,sp.1,sq.1,sp.2,bit]
      have g : sign e (either p q) = 0 := by simp [sign,either,sp.1,sq.2,bit]
      have j : sign e q = -1 := by simp [sign,sq.1,sq.2,bit]
      omega
    have bal' : Balanced (fun q => D q - sign e q) := by
      constructor
      · intro q; dsimp; rw [bal.1, (sign_balanced e).1]; omega
      · intro q r; dsimp
        have hmod := bal.2 q r
        have := (sign_balanced e).2 q r
        omega
    obtain ⟨X,hX,h⟩ := ih _ bal' keep
    refine ⟨insert e X, insert_subset_insert e hX, fun q => ?_⟩
    have hx : e ∉ X := fun m => he (hX m)
    unfold net at *
    rw [sum_insert hx, h q]; omega

omit [DecidableEq R] [DecidableEq C] in
theorem net_balanced (X : Finset (R × C)) : Balanced (net X) := by
  constructor
  · intro p; unfold net; rw [← sum_neg_distrib]
    exact sum_congr rfl fun e _ => (sign_balanced e).1 p
  · intro p q; unfold net; rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => (sign_balanced e).2 p q

def rows (X : Finset (R × C)) (i : R) := (X.filter fun e => e.1 = i).card
def cols (X : Finset (R × C)) (j : C) := (X.filter fun e => e.2 = j).card

theorem net_eq [Fintype R] [Fintype C] (X Y : Finset (R × C)) :
    (∀ p, net X p = net Y p) ↔ rows X = rows Y ∧ cols X = cols Y := by
  constructor
  · intro h
    constructor
    · funext i
      have a := h (fun r => decide (r = i), fun _ => false)
      simp [net,sign,bit] at a
      exact a
    · funext j
      have a := h (fun _ => false, fun c => decide (c = j))
      simp [net,sign,bit] at a
      exact a
  · rintro ⟨hr,hc⟩ p
    have count {I : Type} [DecidableEq I] [Fintype I] (f : R × C → I)
        (b : I → Bool) (Z : Finset (R × C)) :
        (∑ e ∈ Z, bit (b (f e))) = ∑ i, ((Z.filter fun e => f e = i).card : ℤ) * bit (b i) := by
      calc
        _ = ∑ e ∈ Z, ∑ i, if f e = i then bit (b i) else 0 := by simp
        _ = _ := by rw [sum_comm]; simp [← sum_filter]
    unfold net sign
    rw [sum_sub_distrib, sum_sub_distrib, count Prod.fst p.1 X, count Prod.fst p.1 Y,
      count Prod.snd p.2 X, count Prod.snd p.2 Y]
    change (∑ i, (rows X i : ℤ) * bit (p.1 i)) - (∑ j, (cols X j : ℤ) * bit (p.2 j)) =
      (∑ i, (rows Y i : ℤ) * bit (p.1 i)) - (∑ j, (cols Y j : ℤ) * bit (p.2 j))
    rw [hr,hc]

/-- Y witnesses consistent margins. Z is prescribed and E contains all remaining cells. -/
theorem completion [Fintype R] [Fintype C] (Y Z : Finset (R × C)) :
    (∃ X, Z ⊆ X ∧ rows X = rows Y ∧ cols X = cols Y) ↔
      ∀ p, net Y p - net Z p ≤ cap (univ \ Z) p := by
  constructor
  · rintro ⟨X,hX,hm⟩ p
    rw [← (net_eq X Y).mpr hm p]
    have eq : net (X \ Z) p + net Z p = net X p := sum_sdiff hX
    have sub : X \ Z ⊆ univ \ Z := fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
    rw [← eq, add_sub_cancel_right]
    exact le_trans (sum_le_sum fun e _ => le_max_left (sign e p) 0)
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_right _ _)
  · intro ok
    have bal : Balanced (fun p => net Y p - net Z p) := by
      constructor
      · intro p; dsimp; rw [(net_balanced Y).1, (net_balanced Z).1]; omega
      · intro p q; dsimp
        have a := (net_balanced Y).2 p q
        have b := (net_balanced Z).2 p q
        omega
    obtain ⟨A,hA,h⟩ := integral _ _ bal ok
    have hd : Disjoint A Z := disjoint_left.mpr fun _ m => (mem_sdiff.mp (hA m)).2
    refine ⟨A ∪ Z, subset_union_right, (net_eq _ _).mp fun p => ?_⟩
    unfold net at *
    rw [sum_union hd,h p,sub_add_cancel]

#print axioms completion
end Aporilume.Crossing
