import Aporilume.SeqPAV.VariableCuts

/-! CapProduct's finite tuple proof transported to `Partition`. The older
`productPop` requires a `Bands.large` certificate even though the repair
uses only ordered disjoint bands. No fixed first-band bound is needed here. -/
open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Variable

variable {h m B : ℕ} {p : Mat} (b : Partition p h m B)

private lemma cutLe {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : b.cut i ≤ b.cut j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (b.inc k hj).le

private lemma before {i j s t : ℕ} (hij : i < j) (hj : j < m)
    (hs : b.InBand i s) (ht : b.InBand j t) : s < t :=
  hs.2.trans_le ((cutLe b hij hj.le).trans ht.1)

private def bandSet (i : Fin m) := range (b.cut (i.val+1)) \ range (b.cut i.val)

private lemma bandMem {i : Fin m} {t : ℕ} : t ∈ bandSet b i ↔ b.InBand i t := by
  simp [bandSet, Partition.InBand, and_comm]

private def prob (i : Fin m) (t : ℕ) := p t t / b.D i.val

private lemma normalized (i : Fin m) : ∑ t ∈ bandSet b i, prob b i t = 1 := by
  have d : ∑ t ∈ bandSet b i, p t t = b.D i.val := by
    apply eq_sub_of_add_eq
    exact sum_sdiff (f := fun t => p t t) (range_mono (b.inc i i.isLt).le)
  simp only [prob, div_eq_mul_inv, ← sum_mul, d]
  exact mul_inv_cancel₀ (b.pos i i.isLt).ne'

private def tuples := Fintype.piFinset (bandSet b)
private def ballot (x : Fin m → ℕ) := univ.image x
private def wt (x : Fin m → ℕ) := b.D 0 * ∏ i, prob b i (x i)

private lemma coord {x : Fin m → ℕ} (hx : x ∈ tuples b) (i : Fin m) :
    b.InBand i (x i) := (bandMem b).mp (Fintype.mem_piFinset.mp hx i)

private lemma inPrefix {i s : ℕ} (hi : i < m) (hs : b.InBand i s) : s < h :=
  hs.2.trans_le ((cutLe b hi le_rfl).trans_eq b.finish)

private lemma wtNonneg (hm : 2 ≤ m) (pos : ∀ s < h, 0 < p s s)
    {x : Fin m → ℕ} (hx : x ∈ tuples b) : 0 ≤ wt b x := by
  apply mul_nonneg (b.pos 0 (by omega)).le
  refine prod_induction _ (fun z : ℝ => 0 ≤ z) (fun _ _ => mul_nonneg) zero_le_one ?_
  intro i _
  exact div_nonneg (pos _ (inPrefix b i.isLt (coord b hx i))).le (b.pos i i.isLt).le

private lemma supported {x : Fin m → ℕ} (hx : x ∈ tuples b) (i : Fin m)
    {s : ℕ} (hs : b.InBand i s) : s ∈ ballot x ↔ x i = s := by
  refine ⟨fun hmem => ?_, fun e => mem_image.mpr ⟨i, mem_univ _, e⟩⟩
  obtain ⟨k, _, rfl⟩ := mem_image.mp hmem
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact (lt_irrefl _ (before b hki i.isLt (coord b hx k) hs)).elim
  · rfl
  · exact (lt_irrefl _ (before b hik k.isLt hs (coord b hx k))).elim

private lemma total : ∑ x ∈ tuples b, wt b x = b.D 0 := by
  unfold tuples wt
  rw [← mul_sum, ← prod_univ_sum (bandSet b) (prob b)]
  simp [normalized]

-- Restrict just one factor of the product to the requested hit.
private lemma marginal (j : Fin m) {t : ℕ} (ht : b.InBand j t) :
    (∑ x ∈ tuples b, if t ∈ ballot x then wt b x else 0) = b.D 0 * prob b j t := by
  let mask := fun (i : Fin m) (u : ℕ) => if j = i then (if t = u then (1:ℝ) else 0) else 1
  let f := fun i u => prob b i u * mask i u
  calc
    _ = b.D 0 * ∑ x ∈ tuples b, ∏ i, f i (x i) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have e : ∏ i, mask i (x i) = if t = x j then 1 else 0 := by
        unfold mask
        rw [prod_ite_eq, ite_eq_left (mem_univ _)]
      simp only [f, prod_mul_distrib, e, supported b hx j ht, wt]
      by_cases he : x j = t <;> simp [he, Ne.symm]
    _ = b.D 0 * prob b j t := by
      unfold tuples
      rw [← prod_univ_sum (bandSet b) f, prod_eq_single j]
      · simp [f, mask, mul_ite, (bandMem b).mpr ht]
      · intro i _ hij
        simp [f, mask, Ne.symm hij, normalized]
      · simp

private lemma ballotCard {x : Fin m → ℕ} (hx : x ∈ tuples b) :
    Function.Injective x := by
  intro i j e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((before b hij j.isLt (coord b hx i) (coord b hx j)).ne e).elim
  · exact hij
  · exact ((before b hij i.isLt (coord b hx j) (coord b hx i)).ne e.symm).elim

private lemma priorCount {x : Fin m → ℕ} (hx : x ∈ tuples b) (i : Fin m)
    {s : ℕ} (hs : b.InBand i s) :
    i.val ≤ count (ballot x) s ∧ (s ∈ ballot x → count (ballot x) s = i.val) := by
  let A := univ.filter (fun k : Fin m => k < i)
  let B := univ.filter (fun k : Fin m => x k < s)
  have cardA : A.card = i.val := by
    rw [← card_range i.val]
    refine card_bij (fun k _ => k.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
    · exact fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    · intro a ha
      have hai := mem_range.mp ha
      exact ⟨⟨a, hai.trans i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hai⟩, rfl⟩
  have sub : A ⊆ B := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, before b (mem_filter.mp hk).2 i.isLt (coord b hx k) hs⟩
  have c : count (ballot x) s = B.card := by
    rw [count, ballot, filter_image, card_image_of_injective _ (ballotCard b hx)]
  rw [c, ← cardA]
  refine ⟨card_le_card sub, fun hmem => congrArg card (Subset.antisymm ?_ sub)⟩
  intro k hk
  have hks := (mem_filter.mp hk).2
  rw [← (supported b hx i hs).mp hmem] at hks
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact hki
  · exact (lt_irrefl _ hks).elim
  · exact (not_lt_of_ge (before b hik k.isLt (coord b hx i) (coord b hx k)).le hks).elim

private def scores (X : Finset (Fin m → ℕ)) : Mat :=
  fun s t => ∑ x ∈ X, wt b x * unitScore (ballot x) s t

private lemma realize (hm : 2 ≤ m) (pos : ∀ s < h, 0 < p s s)
    (X : Finset (Fin m → ℕ)) (sub : X ⊆ tuples b) :
    Pop h m (∑ x ∈ X, wt b x) (scores b X) := by
  induction X using Finset.induction_on with
  | empty =>
    have e : scores b (∅ : Finset (Fin m → ℕ)) = 0 := by funext s t; simp [scores]
    rw [e, sum_empty]
    exact Pop.zero
  | @insert x X hx ih =>
    have hx' := sub (mem_insert_self x X)
    have cardT : (ballot x).card = m := by
      rw [ballot, card_image_of_injective _ (ballotCard b hx'), card_fin]
    have ok : ballot x ⊆ range h := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (inPrefix b i.isLt (coord b hx' i))
    have e : scores b (insert x X) =
        (fun s t => wt b x * unitScore (ballot x) s t) + scores b X := by
      funext s t
      simp [scores, hx]
    rw [e, sum_insert hx]
    exact Pop.add (Pop.atom _ ok (card_pos.mp (by omega)) cardT.le _ (wtNonneg b hm pos hx'))
      (ih (fun _ ha => sub (mem_insert_of_mem ha)))

private lemma scaledMarginal (i j : Fin m) {t : ℕ} (ht : b.InBand j t) :
    (∑ x ∈ tuples b, (if t ∈ ballot x then wt b x else 0) * (1 / (1 + (i.val : ℝ)))) =
      b.D 0 * p t t / ((1 + (i.val : ℝ)) * b.D j.val) := by
  rw [← sum_mul, marginal b j ht, prob, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev]
  ring

/-- The same finite population supplies the diagonal and comparison scores at all bands. -/
theorem productPop {h m B : ℕ} {p : Mat} (b : Partition p h m B) (hm : 2 ≤ m)
    (pos : ∀ s < h, 0 < p s s) :
    ∃ g : Mat, Pop h m (b.D 0) g ∧ ∀ i < m, ∀ j < m, ∀ s t : ℕ,
      b.InBand i s → b.InBand j t → s ≤ t →
      g s s = b.D 0 * p s s / ((1 + (i : ℝ)) * b.D i) ∧
      g s t ≤ b.D 0 * p t t / ((1 + (i : ℝ)) * b.D j) := by
  have pop := realize b hm pos (tuples b) (Subset.refl _)
  rw [total] at pop
  refine ⟨scores b (tuples b), pop, ?_⟩
  intro i hi j hj s t hs ht _
  constructor
  · refine Eq.trans ?_ (scaledMarginal b ⟨i, hi⟩ ⟨i, hi⟩ hs)
    refine sum_congr rfl fun x hx => ?_
    by_cases hit : s ∈ ballot x
    · simp [unitScore, hit, (priorCount b hx ⟨i, hi⟩ hs).2 hit]
    · simp [unitScore, hit]
  · refine le_trans ?_ (scaledMarginal b ⟨i, hi⟩ ⟨j, hj⟩ ht).le
    refine sum_le_sum fun x hx => ?_
    by_cases hit : t ∈ ballot x
    · simp only [unitScore, hit, ↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (wtNonneg b hm pos hx)
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_right (Nat.cast_le.mpr (priorCount b hx ⟨i, hi⟩ hs).1) _
    · simp [unitScore, hit]

end Aporilume.SeqPAV.Cap.Variable