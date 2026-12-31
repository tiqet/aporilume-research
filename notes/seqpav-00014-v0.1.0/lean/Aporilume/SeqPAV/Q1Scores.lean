import Aporilume.SeqPAV.Q1Product

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

theorem tailMass {u : ℕ} (hu : u ∈ b.tail) :
    (∑ z ∈ b.atoms, if u ∈ names z then b.weight z else 0) = b.D 0 * ((t:ℝ)/b.n) := by
  rw [atoms,sum_product,← b.total,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have no : u ∉ ballot x := fun e => (b.early hx e).not_ge (b.tail_mem.mp hu).1
  calc
    _ = b.wt x / b.choices.card * ∑ A ∈ b.choices, if u ∈ A then (1:ℝ) else 0 := by
      rw [mul_sum]; simp [names,weight,no,mul_ite]
    _ = _ := by rw [b.frequency hu,← mul_assoc,div_mul_cancel₀ _ b.choices_pos.ne']

theorem lastScore : b.g (h-1) (h-1) = b.D 0 * t / (((k+t:ℕ):ℝ)*b.n) := by
  have lt := b.end_lt
  have mem : h-1 ∈ b.tail := b.tail_mem.mpr ⟨by omega,by omega⟩
  calc
    _ = (∑ z ∈ b.atoms, if h-1 ∈ names z then b.weight z else 0) * (1 / ((k+t:ℕ):ℝ)) := by
      rw [g,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      by_cases hit : h-1 ∈ names z
      · obtain ⟨hx,ha⟩ := mem_product.mp hz
        have sz : (names z).card = k+t := by
          rw [names,card_union_of_disjoint (b.apart hx ha),b.headSize hx,(mem_powersetCard.mp ha).2]
        have eq : (names z).filter (· < h-1) = (names z).erase (h-1) := by
          ext u
          have bound (hu : u ∈ names z) : u < h := by
            rcases mem_union.mp hu with e|l
            · exact (b.early hx e).trans lt
            · exact (b.late ha l).2
          rw [mem_filter,mem_erase]
          constructor
          · exact fun a => ⟨a.2.ne,a.1⟩
          · rintro ⟨ne,hu⟩; have := bound hu; exact ⟨hu,by omega⟩
        have den : 1 + (count (names z) (h-1) : ℝ) = ((k+t:ℕ):ℝ) := by
          rw [count,eq,card_erase_of_mem hit,sz]
          have := b.hits
          exact_mod_cast (show 1+(k+t-1) = k+t by omega)
        simp only [unitScore,hit,↓reduceIte,den]
      · simp [unitScore,hit]
    _ = _ := by rw [b.tailMass mem]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem tailAverage (a : Pop h r V p) (o : Ordered h p) {s : ℕ} (hs : s < b.cut k) :
    (t:ℝ) / b.n ≤ p s s / b.D k := by
  have bound : K p h - K p (b.cut k) ≤ b.n * p s s := by
    have eq : K p h - K p (b.cut k) = ∑ u ∈ b.tail, p u u :=
      (eq_sub_of_add_eq (sum_sdiff (f:=fun u => p u u) (range_mono b.end_lt.le))).symm
    rw [eq,← b.tail_size,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu => a.fall o (hs.le.trans (b.tail_mem.mp hu).1) (b.tail_mem.mp hu).2
  have tp : 0 < (t:ℝ) := by exact_mod_cast b.hits
  have np : 0 < (b.n:ℝ) := by exact_mod_cast b.hits.trans_le b.room
  rw [div_le_div_iff₀ np (b.Dpos (show k < k+1 by omega)), b.Dtail,mul_div_cancel₀ _ tp.ne',mul_comm]
  exact bound

theorem suffixBound (a : Pop h r V p) (o : Ordered h p) (pos : ∀ s < h, 0 < p s s)
    {i s u : ℕ} (hi : i < k) (hs : b.InBand i s) (hu : u ∈ b.tail) :
    b.g s u ≤ b.D 0 * p s s / ((1+(i:ℝ))*b.D k) := by
  calc
    _ ≤ (∑ z ∈ b.atoms, if u ∈ names z then b.weight z else 0) * (1/(1+(i:ℝ))) := by
      rw [g,sum_mul]
      refine sum_le_sum fun z hz => ?_
      by_cases hit : u ∈ names z
      · simp only [unitScore,hit,↓reduceIte]
        apply mul_le_mul_of_nonneg_left _ (b.support pos hz).1
        apply one_div_le_one_div_of_le (by positivity)
        have le : i ≤ count (names z) s := by
          apply (b.priorCount (mem_product.mp hz).1 ⟨i,hi⟩ hs).1.trans
          exact card_le_card (filter_subset_filter _ subset_union_left)
        exact add_le_add_right (Nat.cast_le.mpr le) _
      · simp [unitScore,hit]
    _ ≤ b.D 0 * (p s s / b.D k) * (1/(1+(i:ℝ))) := by
      rw [b.tailMass hu]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (b.tailAverage a o (b.inHead hi hs)) (b.Dpos (by omega)).le) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

end Cuts

end Aporilume.SeqPAV.Cap.Q1
