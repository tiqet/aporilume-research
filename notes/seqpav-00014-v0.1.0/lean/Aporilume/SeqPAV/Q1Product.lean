import Aporilume.SeqPAV.Q1Head
import Aporilume.SeqPAV.Q1Symmetry

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

def atoms := b.tuples ×ˢ b.choices
def names (z : (Fin k → ℕ) × Finset ℕ) := ballot z.1 ∪ z.2
def weight (z : (Fin k → ℕ) × Finset ℕ) := b.wt z.1 / b.choices.card
def g : Mat := fun s u => ∑ z ∈ b.atoms, b.weight z * unitScore (names z) s u

theorem early {x : Fin k → ℕ} (hx : x ∈ b.tuples) {u : ℕ} (hu : u ∈ ballot x) :
    u < b.cut k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact b.inHead i.isLt (b.coord hx i)

theorem late {A : Finset ℕ} (ha : A ∈ b.choices) {u : ℕ} (hu : u ∈ A) :
    b.cut k ≤ u ∧ u < h := b.tail_mem.mp ((mem_powersetCard.mp ha).1 hu)

theorem apart {x : Fin k → ℕ} {A : Finset ℕ} (hx : x ∈ b.tuples) (ha : A ∈ b.choices) :
    Disjoint (ballot x) A :=
  disjoint_left.mpr fun _ e l => (b.early hx e).not_ge (b.late ha l).1

theorem headSize {x : Fin k → ℕ} (hx : x ∈ b.tuples) : (ballot x).card = k := by
  rw [ballot,card_image_of_injective _ (b.ballotCard hx),card_fin]

theorem support (pos : ∀ s < h, 0 < p s s) {z} (hz : z ∈ b.atoms) :
    0 ≤ b.weight z ∧ names z ⊆ range h ∧ (names z).card = k+t := by
  obtain ⟨hx,ha⟩ := mem_product.mp hz
  refine ⟨div_nonneg (b.wtNonneg pos hx) b.choices_pos.le, ?_, ?_⟩
  · intro u hu
    apply mem_range.mpr
    rcases mem_union.mp hu with e|l
    · exact (b.early hx e).trans b.end_lt
    · exact (b.late ha l).2
  · rw [names,card_union_of_disjoint (b.apart hx ha),b.headSize hx,(mem_powersetCard.mp ha).2]

theorem massProduct : ∑ z ∈ b.atoms, b.weight z = b.D 0 := by
  rw [atoms,sum_product,← b.total]
  refine sum_congr rfl fun x _ => ?_
  simp only [weight,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ b.choices_pos.ne'

theorem productPop (pos : ∀ s < h, 0 < p s s) : Pop h (k+t) (b.D 0) b.g := by
  suffices ∀ X ⊆ b.atoms, Pop h (k+t) (∑ z ∈ X, b.weight z)
      (fun s u => ∑ z ∈ X, b.weight z * unitScore (names z) s u) by
    rw [← b.massProduct]; exact this _ (Subset.refl _)
  intro X
  induction X using Finset.induction_on with
  | empty => intro _; simp only [sum_empty]; exact .zero
  | @insert z X hz ih =>
    intro sub
    obtain ⟨nn,ok,sz⟩ := b.support pos (sub (mem_insert_self z X))
    have ht := b.hits
    simp only [sum_insert hz]
    exact Pop.add (Pop.atom _ ok (card_pos.mp (by omega)) sz.le _ nn)
      (ih fun _ h => sub (mem_insert_of_mem h))

theorem headColumn {u : ℕ} (hu : u < b.cut k) (s : ℕ) (hs : s ≤ b.cut k) :
    b.g s u = ∑ x ∈ b.tuples, b.wt x * unitScore (ballot x) s u := by
  rw [g,atoms,sum_product]
  refine sum_congr rfl fun x _ => ?_
  have cp := b.choices_pos
  calc
    _ = ∑ _A ∈ b.choices, b.wt x / b.choices.card * unitScore (ballot x) s u := by
      refine sum_congr rfl fun A ha => ?_
      have no : u ∉ A := fun e => hu.not_ge (b.late ha e).1
      have eq : count (ballot x ∪ A) s = count (ballot x) s := by
        unfold count
        apply congrArg card
        ext v
        simp only [mem_filter, mem_union]
        exact ⟨fun ⟨e,l⟩ => ⟨e.resolve_right (fun a => (l.trans_le hs).not_ge (b.late ha a).1),l⟩,
          fun ⟨e,l⟩ => ⟨Or.inl e,l⟩⟩
      simp [weight,unitScore,names,no,eq]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ cp.ne']

theorem tailColumn {u : ℕ} (hu : u ∈ b.tail) (s : ℕ) :
    b.g s u = ∑ x ∈ b.tuples, b.wt x / b.choices.card *
      ∑ A ∈ b.choices, if u ∈ A then 1 / (1 + ((count (ballot x) s + count A s : ℕ):ℝ)) else 0 := by
  rw [g,atoms,sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A ha => ?_
  have no : u ∉ ballot x := fun e => (b.early hx e).not_ge (b.tail_mem.mp hu).1
  have eq : count (ballot x ∪ A) s = count (ballot x) s + count A s := by
    unfold count
    rw [filter_union,card_union_of_disjoint ((b.apart hx ha).mono (filter_subset _ _) (filter_subset _ _))]
  simp [weight,unitScore,names,no,eq]

theorem symmetric {s u : ℕ} (hs : s ∈ b.tail) (su : s ≤ u) (uh : u < h) : b.g s s = b.g s u := by
  have hu := b.tail_mem.mpr ⟨(b.tail_mem.mp hs).1.trans su,uh⟩
  rw [b.tailColumn hs,b.tailColumn hu]
  refine sum_congr rfl fun x _ => congrArg (b.wt x / b.choices.card * ·) ?_
  exact b.exchange hs hu le_rfl su (fun d => 1 / (1 + ((count (ballot x) s + d : ℕ):ℝ)))

end Cuts

end Aporilume.SeqPAV.Cap.Q1
