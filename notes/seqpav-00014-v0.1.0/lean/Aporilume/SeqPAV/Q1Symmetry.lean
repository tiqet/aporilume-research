import Aporilume.SeqPAV.Q1Cuts

open Finset
noncomputable section
namespace Aporilume.SeqPAV.Cap.Q1

namespace Cuts
variable {h k t r : ℕ} {p : Mat} {V : ℝ} (b : Cuts p h k t)

/-- The suffix law is invariant even with any fixed past and head ballot. -/
theorem exchange {u v s : ℕ} (hu : u ∈ b.tail) (hv : v ∈ b.tail) (su : s ≤ u) (sv : s ≤ v)
    (f : ℕ → ℝ) :
    (∑ A ∈ b.choices, if u ∈ A then f (count A s) else 0) =
      ∑ A ∈ b.choices, if v ∈ A then f (count A s) else 0 := by
  let e := Equiv.swap u v
  have closed (A : Finset ℕ) (ha : A ∈ b.choices) : A.image e ∈ b.choices := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    refine mem_powersetCard.mpr ⟨?_, (card_image_of_injective _ e.injective).trans sz⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    by_cases a : y = u
    · simpa [e,a] using hv
    by_cases c : y = v
    · simpa [e,c] using hu
    rw [show e y = y from Equiv.swap_apply_of_ne_of_ne a c]
    exact sub hy
  have inv (A : Finset ℕ) (_ : A ∈ b.choices) : (A.image e).image e = A := by
    rw [image_image, show (⇑e ∘ ⇑e) = id by funext x; exact Equiv.swap_apply_self u v x, image_id]
  refine sum_bij' (fun A _ => A.image e) (fun A _ => A.image e) closed closed inv inv ?_
  intro A _
  have mem : v ∈ A.image e ↔ u ∈ A := by
    rw [show v = e u from (Equiv.swap_apply_left u v).symm]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact e.injective he ▸ hx
    · exact fun h => mem_image_of_mem e h
  have eq : count (A.image e) s = count A s := by
    rw [count, filter_image, card_image_of_injective _ e.injective, count]
    apply congrArg card
    apply filter_congr
    intro x _
    by_cases a : x = u
    · simp [a,e,not_lt.mpr su,not_lt.mpr sv]
    by_cases c : x = v
    · simp [c,e,not_lt.mpr su,not_lt.mpr sv]
    rw [show e x = x from Equiv.swap_apply_of_ne_of_ne a c]
  simp only [mem,eq]

theorem frequency {u : ℕ} (hu : u ∈ b.tail) :
    (∑ A ∈ b.choices, if u ∈ A then (1:ℝ) else 0) = b.choices.card * ((t:ℝ) / b.n) := by
  have np : 0 < (b.n:ℝ) := by exact_mod_cast (b.hits.trans_le b.room)
  have eq : (b.n:ℝ) * (∑ A ∈ b.choices, if u ∈ A then (1:ℝ) else 0) = b.choices.card * (t:ℝ) := by
    rw [← b.tail_size, ← nsmul_eq_mul, ← sum_const]
    calc
      _ = ∑ v ∈ b.tail, ∑ A ∈ b.choices, if v ∈ A then (1:ℝ) else 0 := by
        exact sum_congr rfl fun v hv => b.exchange hu hv (Nat.zero_le _) (Nat.zero_le _) (fun _ => 1)
      _ = _ := by
        rw [sum_comm]
        conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro A ha
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
        rw [sum_boole, show b.tail.filter (· ∈ A) = A by ext; simp; exact fun h => sub h,sz]
  rw [← mul_div_assoc, eq_div_iff np.ne', mul_comm]
  exact eq

end Cuts

end Aporilume.SeqPAV.Cap.Q1
