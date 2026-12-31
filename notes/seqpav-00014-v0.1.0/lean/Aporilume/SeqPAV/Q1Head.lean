import Aporilume.SeqPAV.Q1Cuts

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

theorem before {i j s u : ℕ} (hij : i < j) (hj : j < k)
    (hs : b.InBand i s) (ht : b.InBand j u) : s < u :=
  hs.2.trans_le ((b.cut_le hij (by omega)).trans ht.1)

def bandSet (i : Fin k) := range (b.cut (i.val+1)) \ range (b.cut i.val)

theorem bandMem {i : Fin k} {u : ℕ} : u ∈ bandSet b i ↔ b.InBand i u := by
  simp [bandSet, InBand, and_comm]

def prob (i : Fin k) (u : ℕ) := p u u / b.D i.val

theorem normalized (i : Fin k) : ∑ u ∈ bandSet b i, prob b i u = 1 := by
  have d : ∑ u ∈ bandSet b i, p u u = b.D i.val := by
    rw [b.Dhead i.isLt]
    apply eq_sub_of_add_eq
    exact sum_sdiff (f := fun u => p u u) (range_mono (b.inc i (by omega)).le)
  simp only [prob, div_eq_mul_inv, ← sum_mul, d]
  exact mul_inv_cancel₀ (b.Dpos (show i.val < k+1 by omega)).ne'

def tuples := Fintype.piFinset (bandSet b)
def ballot (x : Fin k → ℕ) := univ.image x
def wt (x : Fin k → ℕ) := b.D 0 * ∏ i, prob b i (x i)

theorem coord {x : Fin k → ℕ} (hx : x ∈ tuples b) (i : Fin k) :
    b.InBand i (x i) := (bandMem b).mp (Fintype.mem_piFinset.mp hx i)

theorem inHead {i s : ℕ} (hi : i < k) (hs : b.InBand i s) : s < b.cut k :=
  hs.2.trans_le (b.cut_le hi (by omega))

theorem wtNonneg (pos : ∀ s < h, 0 < p s s)
    {x : Fin k → ℕ} (hx : x ∈ tuples b) : 0 ≤ wt b x := by
  apply mul_nonneg (b.Dpos (show 0 < k+1 by omega)).le
  refine prod_induction _ (fun z : ℝ => 0 ≤ z) (fun _ _ => mul_nonneg) zero_le_one ?_
  intro i _
  exact div_nonneg (pos _ ((inHead b i.isLt (coord b hx i)).trans b.end_lt)).le (b.Dpos (show i.val < k+1 by omega)).le

theorem supported {x : Fin k → ℕ} (hx : x ∈ tuples b) (i : Fin k)
    {s : ℕ} (hs : b.InBand i s) : s ∈ ballot x ↔ x i = s := by
  refine ⟨fun hmem => ?_, fun e => mem_image.mpr ⟨i, mem_univ _, e⟩⟩
  obtain ⟨l, _, rfl⟩ := mem_image.mp hmem
  rcases lt_trichotomy l i with hki | rfl | hik
  · exact (lt_irrefl _ (before b hki i.isLt (coord b hx l) hs)).elim
  · rfl
  · exact (lt_irrefl _ (before b hik l.isLt hs (coord b hx l))).elim

theorem total : ∑ x ∈ tuples b, wt b x = b.D 0 := by
  unfold tuples wt
  rw [← mul_sum, ← prod_univ_sum (bandSet b) (prob b)]
  simp [normalized]

-- Restrict just one factor of the product to the requested hit.
theorem marginal (j : Fin k) {u : ℕ} (ht : b.InBand j u) :
    (∑ x ∈ tuples b, if u ∈ ballot x then wt b x else 0) = b.D 0 * prob b j u := by
  let mask := fun (i : Fin k) (z : ℕ) => if j = i then (if u = z then (1:ℝ) else 0) else 1
  let f := fun i u => prob b i u * mask i u
  calc
    _ = b.D 0 * ∑ x ∈ tuples b, ∏ i, f i (x i) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have e : ∏ i, mask i (x i) = if u = x j then 1 else 0 := by
        unfold mask
        rw [prod_ite_eq, ite_eq_left (mem_univ _)]
      simp only [f, prod_mul_distrib, e, supported b hx j ht, wt]
      by_cases he : x j = u <;> simp [he, Ne.symm]
    _ = b.D 0 * prob b j u := by
      unfold tuples
      rw [← prod_univ_sum (bandSet b) f, prod_eq_single j]
      · simp [f, mask, mul_ite, (bandMem b).mpr ht]
      · intro i _ hij
        simp [f, mask, Ne.symm hij, normalized]
      · simp

theorem ballotCard {x : Fin k → ℕ} (hx : x ∈ tuples b) :
    Function.Injective x := by
  intro i j e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((before b hij j.isLt (coord b hx i) (coord b hx j)).ne e).elim
  · exact hij
  · exact ((before b hij i.isLt (coord b hx j) (coord b hx i)).ne e.symm).elim

theorem priorCount {x : Fin k → ℕ} (hx : x ∈ tuples b) (i : Fin k)
    {s : ℕ} (hs : b.InBand i s) :
    i.val ≤ count (ballot x) s ∧ (s ∈ ballot x → count (ballot x) s = i.val) := by
  let A := univ.filter (fun l : Fin k => l < i)
  let B := univ.filter (fun l : Fin k => x l < s)
  have cardA : A.card = i.val := by
    rw [← card_range i.val]
    refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
    · exact fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    · intro a ha
      have hai := mem_range.mp ha
      exact ⟨⟨a, hai.trans i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hai⟩, rfl⟩
  have sub : A ⊆ B := by
    intro l hk
    exact mem_filter.mpr ⟨mem_univ _, before b (mem_filter.mp hk).2 i.isLt (coord b hx l) hs⟩
  have c : count (ballot x) s = B.card := by
    rw [count, ballot, filter_image, card_image_of_injective _ (ballotCard b hx)]
  rw [c, ← cardA]
  refine ⟨card_le_card sub, fun hmem => congrArg card (Subset.antisymm ?_ sub)⟩
  intro l hk
  have hks := (mem_filter.mp hk).2
  rw [← (supported b hx i hs).mp hmem] at hks
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases lt_trichotomy l i with hki | rfl | hik
  · exact hki
  · exact (lt_irrefl _ hks).elim
  · exact (not_lt_of_ge (before b hik l.isLt (coord b hx i) (coord b hx l)).le hks).elim


end Cuts

end Aporilume.SeqPAV.Cap.Q1
