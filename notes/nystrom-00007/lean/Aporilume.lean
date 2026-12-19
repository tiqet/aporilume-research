module

public import Aporilume.Anisotropic
public import Aporilume.Interior
public import Aporilume.Polar
public import Aporilume.Inertia
public import Aporilume.Trace
public import Aporilume.Bridge
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-sum core of the two-level Nyström argument.
`r,s` count high and low eigenvalues. The determinant inclusion identity
and its differentiation are inputs, not verified here. -/

open Finset
public section
noncomputable section
namespace Aporilume

/-- Tilting a finite mass by a nonnegative increasing score cannot lower its mean. -/
theorem tilt_mean (S : Finset ℕ) (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hg : Monotone g) (hW : 0 < ∑ i ∈ S, w i) (hG : 0 < ∑ i ∈ S, w i * g i) :
    (∑ i ∈ S, w i * i) / (∑ i ∈ S, w i) ≤
      (∑ i ∈ S, w i * g i * i) / (∑ i ∈ S, w i * g i) := by
  have step (i j : ℕ) :
      w i * i * (w j * g j) + w i * g i * (w j * j) ≤
      w i * g i * i * w j + w i * (w j * g j * j) := by
    have h : 0 ≤ ((i : ℝ) - j) * (g i - g j) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))
          (sub_nonpos.mpr (hg hij))
      · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)) (sub_nonneg.mpr (hg hji))
    linarith only [mul_nonneg (mul_nonneg (hw i) (hw j)) h]
  have total := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => step i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at total
  apply (div_le_div_iff₀ hW hG).mpr
  linarith only [total]

def mass (r s k : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  (r.choose i : ℝ) * s.choose (k-i) * (1+t)^i

/-- Count ways to mark l selected highs and l unselected lows. -/
def marks (s k l i : ℕ) : ℝ := (i.choose l : ℝ) * (s+i-k).choose l

def avg (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (k+1), w i * i) / (∑ i ∈ range (k+1), w i)

private theorem low_count (s j l : ℕ) (hl : 0 < l) :
    s.choose j * (s-j).choose l = s.choose l * (s-l).choose j := by
  by_cases h : j+l ≤ s
  · calc
      _ = s.choose (s-j) * (s-j).choose l := by rw [Nat.choose_symm (by omega : j ≤ s)]
      _ = s.choose l * (s-l).choose (s-j-l) := Nat.choose_mul (by omega)
      _ = _ := by rw [show s-j-l = s-l-j by omega, Nat.choose_symm (show j ≤ s-l by omega)]
  · by_cases hj : j = 0
    · subst j; simp
    rw [Nat.choose_eq_zero_of_lt (show s-j < l by omega),
      Nat.choose_eq_zero_of_lt (show s-l < j by omega), mul_zero, mul_zero]

/-- Conditioning removes l indices of each type and shifts the high count by l. -/
theorem marked_sum {r s k l : ℕ} (t : ℝ) (hl : 0 < l) (hk : l ≤ k) (f : ℕ → ℝ) :
    (∑ i ∈ range (k+1), mass r s k t i * marks s k l i * f i) =
    ((r.choose l : ℝ) * s.choose l * (1+t)^l) *
      ∑ i ∈ range (k-l+1), mass (r-l) (s-l) (k-l) t i * f (l+i) := by
  rw [show k+1 = l+(k-l+1) by omega, sum_range_add, sum_eq_zero (s := range l) (by
    intro i hi
    simp [marks, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik := mem_range.mp hi
  have high : (r.choose (l+i) : ℝ) * (l+i).choose l = (r.choose l : ℝ) * (r-l).choose i := by
    exact_mod_cast (show r.choose (l+i) * (l+i).choose l = r.choose l * (r-l).choose i by
      rw [Nat.choose_mul (show l ≤ l+i by omega), Nat.add_sub_cancel_left])
  have low : (s.choose (k-l-i) : ℝ) * (s-(k-l-i)).choose l =
      (s.choose l : ℝ) * (s-l).choose (k-l-i) := by exact_mod_cast low_count s (k-l-i) l hl
  unfold mass marks
  rw [show k-(l+i) = k-l-i by omega, show s+(l+i)-k = s-(k-l-i) by omega, pow_add]
  calc
    _ = ((r.choose (l+i) : ℝ) * (l+i).choose l) *
        ((s.choose (k-l-i) : ℝ) * (s-(k-l-i)).choose l) *
        (1+t)^l * (1+t)^i * f (l+i) := by ring
    _ = _ := by rw [high, low]; ring

/-- Logarithmic-derivative expression for the diagonal divided by f_ll. -/
def ratio (r s k l : ℕ) (t : ℝ) : ℝ :=
  (1+t)*l + t * (avg (k-l) (mass (r-l) (s-l) (k-l) t) - avg k (mass r s k t))

theorem ratio_lower {r s k l : ℕ} {t : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hr : l ≤ r) (hs : l ≤ s) (hk : l ≤ k) (hc : k+l ≤ r+s) :
    (l : ℝ) ≤ ratio r s k l t := by
  let i := min r k
  have hi : i ∈ range (k+1) := mem_range.mpr (by omega)
  have hw (j : ℕ) : 0 ≤ mass r s k t j := by unfold mass; positivity
  have hp : 0 < mass r s k t i := by
    have h₁ := Nat.choose_pos (show i ≤ r by omega)
    have h₂ := Nat.choose_pos (show k-i ≤ s by omega)
    unfold mass
    positivity
  have hm : 0 < marks s k l i := by
    have h₁ := Nat.choose_pos (show l ≤ i by omega)
    have h₂ := Nat.choose_pos (show l ≤ s+i-k by omega)
    unfold marks
    positivity
  have mono : Monotone (marks s k l) := by
    intro x y h
    unfold marks
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_choose l h)
      (by exact_mod_cast Nat.choose_le_choose l (show s+x-k ≤ s+y-k by omega))
      (by positivity) (by positivity)
  have h := tilt_mean (range (k+1)) (mass r s k t) (marks s k l) hw mono
    (sum_pos' (fun j _ => hw j) ⟨i,hi,hp⟩)
    (sum_pos' (fun j _ => mul_nonneg (hw j) (by unfold marks; positivity))
      ⟨i,hi,mul_pos hp hm⟩)
  have den := marked_sum (r := r) (s := s) t hl hk (fun _ => 1)
  simp only [mul_one] at den
  have num := marked_sum (r := r) (s := s) t hl hk (fun j => (j : ℝ))
  have hden := sum_pos' (s := range (k+1)) (f := fun j => mass r s k t j * marks s k l j)
    (fun j _ => mul_nonneg (hw j) (by unfold marks; positivity)) ⟨i,hi,mul_pos hp hm⟩
  rw [den] at hden
  have hcpos : 0 < (r.choose l : ℝ) * s.choose l * (1+t)^l := by
    have h₁ := Nat.choose_pos hr
    have h₂ := Nat.choose_pos hs
    positivity
  have hd := pos_of_mul_pos_right hden hcpos.le
  rw [num,den,mul_div_mul_left _ _ hcpos.ne'] at h
  simp only [Nat.cast_add, mul_add, sum_add_distrib, ← sum_mul] at h
  rw [add_div, mul_div_cancel_left₀ _ hd.ne'] at h
  unfold ratio avg
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

/-- The diagonal f_ll in the generating-function expansion. -/
def diagonal (r s k l : ℕ) (t : ℝ) : ℝ :=
  t^l * ∑ i ∈ range (k-l+1), mass (r-l) (s-l) (k-l) t i

theorem pivot_pos {r s k l : ℕ} {t : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hr : l ≤ r) (hs : l ≤ s) (hk : l ≤ k) (hc : k+l ≤ r+s) :
    0 < diagonal r s k l t * ratio r s k l t := by
  have hg := ratio_lower ht hl hr hs hk hc
  refine mul_pos ?_ (lt_of_lt_of_le (by exact_mod_cast hl : (0 : ℝ) < l) hg)
  unfold diagonal
  refine mul_pos (pow_pos ht l) (sum_pos' (fun j _ => by unfold mass; positivity) ?_)
  let i := min (r-l) (k-l)
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  have h₁ := Nat.choose_pos (show i ≤ r-l by omega)
  have h₂ := Nat.choose_pos (show k-l-i ≤ s-l by omega)
  unfold mass
  positivity

/-- A grouped inclusion sum over all subsets of L. -/
def row {α : Type} (p : Finset α → ℝ) (c : ℕ → ℕ → ℝ) (L : Finset α) : ℝ :=
  ∑ j ∈ range (L.card+1), c L.card j * ∑ J ∈ L.powersetCard j, p J

/-- Equality of rows at each order forces equality of the unknowns at each order.
No assumption on the sign or size of the strictly lower coefficients is needed. -/
theorem recover {α : Type} (p : Finset α → ℝ) (c : ℕ → ℕ → ℝ) (m : ℕ)
    (pivot : ∀ l, 0 < l → l ≤ m → 0 < c l l)
    (rows : ∀ A B, A.card = B.card → A.card ≤ m → row p c A = row p c B) :
    ∀ l ≤ m, ∀ A B : Finset α, A.card = l → B.card = l → p A = p B := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl A B ha hb
    by_cases hz : l = 0
    · rw [card_eq_zero.mp (ha.trans hz), card_eq_zero.mp (hb.trans hz)]
    have lower : (∑ j ∈ range l, c l j * ∑ J ∈ A.powersetCard j, p J) =
        ∑ j ∈ range l, c l j * ∑ J ∈ B.powersetCard j, p J := by
      refine sum_congr rfl fun j hj => ?_
      have h := mem_range.mp hj
      obtain ⟨U,hu⟩ := exists_subset_card_eq (show j ≤ A.card by omega)
      have same (X : Finset α) (hx : X.card = l) :
          (∑ J ∈ X.powersetCard j, p J) = l.choose j • p U := by
        rw [sum_congr rfl (g := fun _ => p U) (fun J hJ =>
          ih j h (by omega) J U (mem_powersetCard.mp hJ).2 hu.2)]
        rw [sum_const, card_powersetCard, hx]
      rw [same A ha, same B hb]
    have eq := rows A B (ha.trans hb.symm) (by omega)
    unfold row at eq
    rw [sum_range_succ, sum_range_succ, powersetCard_self, powersetCard_self,
      sum_singleton, sum_singleton, ha, hb, lower] at eq
    exact mul_left_cancel₀ (pivot l (by omega) hl).ne' (add_left_cancel eq)

/-- The two-level specialization. Only the diagonal is specified; the
remaining entries are arbitrary. The row identity is the analytic input. -/
theorem spectral_recovery {r s k m : ℕ} {t : ℝ} (ht : 0 < t)
    (hr : m ≤ r) (hs : m ≤ s) (hk : m ≤ k) (hc : k+m ≤ r+s)
    (p : Finset (Fin (r+s)) → ℝ) (c : ℕ → ℕ → ℝ)
    (diag : ∀ l, 0 < l → l ≤ m → c l l = diagonal r s k l t * ratio r s k l t)
    (zero : ∀ A, A.card ≤ m → row p c A = 0) :
    ∀ l ≤ m, ∀ A B : Finset (Fin (r+s)), A.card = l → B.card = l → p A = p B := by
  apply recover p c m
  · intro l hl h
    rw [diag l hl h]
    exact pivot_pos ht hl (h.trans hr) (h.trans hs) (h.trans hk) (by omega)
  · intro A B he h
    rw [zero A h, zero B (he ▸ h)]

#print axioms ratio_lower
#print axioms pivot_pos
#print axioms recover
#print axioms spectral_recovery

end Aporilume
