import Aporilume.SeqPAV.Q1Scores

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

private lemma scaledMarginal (i j : Fin k) {t : ℕ} (ht : b.InBand j t) :
    (∑ x ∈ tuples b, (if t ∈ ballot x then wt b x else 0) * (1 / (1 + (i.val : ℝ)))) =
      b.D 0 * p t t / ((1 + (i.val : ℝ)) * b.D j.val) := by
  rw [← sum_mul, marginal b j ht, prob, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev]
  ring

private theorem headPair (pos : ∀ s < h, 0 < p s s) :
    ∀ i < k, ∀ j < k, ∀ s u : ℕ, b.InBand i s → b.InBand j u →
      b.g s s = b.D 0 * p s s / ((1 + (i : ℝ)) * b.D i) ∧
      b.g s u ≤ b.D 0 * p u u / ((1 + (i : ℝ)) * b.D j) := by
  intro i hi j hj s t hs ht
  rw [b.headColumn (b.inHead hi hs) s (b.inHead hi hs).le,
    b.headColumn (b.inHead hj ht) s (b.inHead hi hs).le]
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
      apply mul_le_mul_of_nonneg_left _ (wtNonneg b pos hx)
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_right (Nat.cast_le.mpr (priorCount b hx ⟨i, hi⟩ hs).1) _
    · simp [unitScore, hit]

theorem tail_iff {u : ℕ} : b.InBand k u ↔ u ∈ b.tail := by
  rw [InBand,b.finish,b.tail_mem]

def HeadLaw := ∀ i < k, ∀ j < k+1, ∀ s u : ℕ, b.InBand i s → b.InBand j u → s ≤ u →
    b.g s s = b.D 0 * p s s / ((1 + (i : ℝ)) * b.D i) ∧
    b.g s u ≤ b.D 0 * p s s / ((1 + (i : ℝ)) * b.D j)

theorem positive (a : Pop h r V p) (o : Ordered h p) (last : p (h-1) (h-1) = 1)
    (s : ℕ) (hs : s < h) : 0 < p s s := by
  have le := a.fall o (show s ≤ h-1 by omega) (by omega)
  exact zero_lt_one.trans_le (last ▸ le : 1 ≤ p s s)

theorem repair (a : Pop h r V p) (o : Ordered h p) (last : p (h-1) (h-1) = 1) :
    Pop h (k+t) (b.D 0) b.g ∧ b.HeadLaw ∧
    (∀ s u : ℕ, b.InBand k s → s ≤ u → u < h → b.g s s = b.g s u) ∧
    b.g (h-1) (h-1) = b.D 0 * t / (((k+t:ℕ):ℝ)*b.n) := by
  have pos := positive a o last
  refine ⟨b.productPop pos,?_,fun _ _ hs => b.symmetric (b.tail_iff.mp hs), b.lastScore⟩
  intro i hi j hj s u hs hu su
  refine ⟨(b.headPair pos i hi i hi s s hs hs).1,?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · have dp := b.Dpos (show 0 < k+1 by omega)
    have dj := b.Dpos hj
    exact (b.headPair pos i hi j lt s u hs hu).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a.fall o su ((b.inHead lt hu).trans b.end_lt)) dp.le) (by positivity))
  · exact b.suffixBound a o pos hi hs (b.tail_iff.mp hu)

end Cuts

end Aporilume.SeqPAV.Cap.Q1
