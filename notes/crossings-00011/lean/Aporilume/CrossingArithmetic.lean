module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Crossing proof arithmetic

Arithmetic core of Sections 5 and 6.2 of connectivity-manuscript.md.
Arithmetic facts only, not a proof of the full crossing theorem.
-/

public section
namespace Aporilume.CrossingArithmetic

open scoped BigOperators

/-- All rows outside a violating pair have residual strictly below t. -/
theorem conflict_low {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℕ) (d t : ℕ) (a b : ι)
    (hab : a ≠ b) (hcap : ∀ i, x i ≤ d + t)
    (htotal : (∑ i, x i) = d + 3 * t)
    (hbad : d + 2 * t < x a + x b) :
    t < x a ∧ t < x b ∧ ∀ i, i ≠ a → i ≠ b → x i < t := by
  have haCap := hcap a
  have hbCap := hcap b
  refine ⟨by omega, by omega, ?_⟩
  intro i hia hib
  have hbMem : b ∈ (Finset.univ : Finset ι).erase a := by
    simp [Ne.symm hab]
  have hiMem : i ∈ ((Finset.univ : Finset ι).erase a).erase b := by
    simp [hia, hib]
  have hsumA := Finset.sum_erase_add (Finset.univ : Finset ι) x (Finset.mem_univ a)
  have hsumB := Finset.sum_erase_add ((Finset.univ : Finset ι).erase a) x hbMem
  have hle : x i ≤ ∑ j ∈ ((Finset.univ : Finset ι).erase a).erase b, x j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) hiMem
  omega

/-- No different pair can become violated after a bounded one-cell operation,
provided the singleton bounds hold after that operation. -/
theorem no_new_conflict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℕ) (d t : ℕ) (a b i j : ι)
    (hab : a ≠ b) (hcap : ∀ k, x k ≤ d + t)
    (htotal : (∑ k, x k) = d + 3 * t)
    (hbad : d + 2 * t < x a + x b)
    (hnewcap : ∀ k, y k ≤ d + t)
    (hstep : ∀ k, y k ≤ x k + 1)
    (hout : (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) :
    y i + y j ≤ d + 2 * t := by
  have hlow := (conflict_low x d t a b hab hcap htotal hbad).2.2
  rcases hout with hi | hj
  · have hiLow := hlow i hi.1 hi.2
    have hiStep := hstep i
    have hjCap := hnewcap j
    omega
  · have hjLow := hlow j hj.1 hj.2
    have hjStep := hstep j
    have hiCap := hnewcap i
    omega

/-- Heavy rows outside the conflict have at least one surplus singleton. -/
theorem heavy_reserve (u alpha beta x d t : ℕ)
    (hrow : u = alpha + beta + x) (hbeta : beta ≤ d)
    (hlow : x < t) (hheavy : d + t < u) :
    u - (d + t) < alpha := by
  omega

/-- A conflicting anchor cannot be saturated by a one-cell word. -/
theorem conflicting_row_unsaturated (u b alpha beta x tau t : ℕ)
    (hrow : u = alpha + beta + x) (hword : b = alpha + beta + tau)
    (htau : tau ≤ t) (hhigh : t < x) :
    b < u := by
  omega

/-- All nonanchor rows have quota at most t in the hard regime:
the other middle rows consume at least g-1 outside zeros. -/
theorem hard_nonanchor_bound (u g delta t : ℕ)
    (hgap : delta < g) (hout : u + (g - 1) ≤ t + delta) :
    u ≤ t := by
  omega

/-- Anchor row caps follow from the two singleton quotas and the required
middle-row traversal. -/
theorem hard_anchor_bound (w ea eb delta d t g ba : ℕ)
    (hw : w = ea + eb + delta + d + t)
    (hgap : delta < g) (hvisit : ba + eb + g ≤ w) :
    ba < ea + d + t := by
  omega

/-- The anchor pair inequality is equivalent to the nontriple outside budget. -/
theorem pair_budget (xa xb ua ub s d t delta z : ℕ)
    (hquota : ua + ub + delta = s + 2 * d + 2 * t)
    (hres : xa + xb + (s + d - z) = ua + ub)
    (hz : z ≤ s + d) :
    xa + xb ≤ d + 2 * t ↔ z ≤ delta := by
  omega

/-- Extending a short interval containing the extracted crossing uses at
most its original deficit. The geometric existence of that interval/window
is a separate proof obligation. -/
theorem short_window_budget (g len oldCost eps newCost : ℕ)
    (hshort : len ≤ g) (hold : oldCost ≤ len)
    (hcoverage : g ≤ len - oldCost + eps)
    (hnew : newCost ≤ oldCost + (g - len)) :
    newCost ≤ eps := by
  omega

#print axioms conflict_low
#print axioms no_new_conflict
#print axioms heavy_reserve
#print axioms conflicting_row_unsaturated
#print axioms hard_nonanchor_bound
#print axioms hard_anchor_bound
#print axioms pair_budget
#print axioms short_window_budget

end Aporilume.CrossingArithmetic
