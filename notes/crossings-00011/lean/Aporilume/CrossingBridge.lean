module

public import Aporilume.CrossingRepair
public import Aporilume.CrossingThreshold

/-! Realize the prefix-count interface from the actual physical columns. -/
@[expose] public section
namespace Aporilume.Crossing.Blocks
open Finset
variable {h w : ℕ}

def pre (m : Fin w → ℕ) (n : ℕ) := ∑ j : Fin w, if j.val < n then m j else 0

theorem pre_step {m : Fin w → ℕ} (hm : ∀ j, m j ≤ 1) : UnitStep (pre m) := by
  intro n
  constructor
  · apply sum_le_sum; intro j _; split_ifs <;> omega
  by_cases hn : n < w
  · have one : (∑ j : Fin w, if j = ⟨n,hn⟩ then (1 : ℕ) else 0) = 1 := by simp
    unfold pre
    rw [← one, ← sum_add_distrib]
    apply sum_le_sum; intro j _
    have := hm j
    have e : (⟨n,hn⟩ : Fin w).val = n := rfl
    split_ifs <;> omega
  · have e : pre m (n+1) = pre m n := by
      apply sum_congr rfl; intro j _; split_ifs <;> omega
    omega

def InBlock (b : Lengths h) (i : Fin h) (k : ℕ) := start b i ≤ k ∧ k < start b i + b i
instance (b : Lengths h) (i : Fin h) (k : ℕ) : Decidable (InBlock b i k) := by
  unfold InBlock; infer_instance

theorem amount (m : Fin w → ℕ) (b : Lengths h) (i : Fin h) :
    used (pre m) b i = ∑ j, if InBlock b i j.val then m j else 0 := by
  unfold used pre
  apply Nat.sub_eq_of_eq_add
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _; unfold InBlock; split_ifs <;> omega

theorem ordered (b : Lengths h) {i j : Fin h} (l : i < j) : start b i + b i ≤ start b j := by
  have d : (∑ k : Fin h, if k = i then b k else 0) = b i := by simp
  unfold start
  rw [← d,← sum_add_distrib]
  apply sum_le_sum; intro k _
  by_cases e : k = i
  · subst k; simp [l]
  · simp only [ite_eq_right e]; split_ifs <;> omega

theorem realize {b : Lengths h} (tot : ∑ i, b i = w) (supp : Interval b) :
    ∃ p : Fin w → Fin h, (∀ j i, InBlock b i j.val ↔ p j = i) ∧
      (∀ j k : Fin w, k.val = j.val + 1 → (p j).val ≤ (p k).val + 1 ∧ (p k).val ≤ (p j).val + 1) ∧
      rows (selected p) = b := by
  have ex (j : Fin w) : ∃ i, InBlock b i j.val := by
    let f := fun k : ℕ => if j.val < k then 1 else 0
    have u : UnitStep f := by intro n; unfold f; split_ifs <;> omega
    have t := telescope u b
    rw [tot] at t
    by_contra! no
    have eq (i : Fin h) (_ : i ∈ univ) : used f b i = 0 := by
      have := no i; unfold InBlock at this; unfold used f; split_ifs <;> omega
    rw [sum_eq_zero eq] at t
    simp [f] at t
  choose p hp using ex
  have iff' (j : Fin w) (i : Fin h) : InBlock b i j.val ↔ p j = i := by
    refine ⟨fun m => ?_,fun e => e ▸ hp j⟩
    have a := hp j
    unfold InBlock at a m
    rcases lt_trichotomy (p j) i with l|e|l
    · have := ordered b l; omega
    · exact e
    · have := ordered b l; omega
  refine ⟨p,iff',?_,?_⟩
  · intro j k jk
    have u := hp j; have v := hp k
    unfold InBlock at u v
    have le : p j ≤ p k := by by_contra! l; have := ordered b l; omega
    refine ⟨by omega,?_⟩
    by_contra! d
    let i := (⟨(p j).val + 1, by omega⟩ : Fin h)
    have e : i.val = (p j).val + 1 := rfl
    have a : p j < i := by omega
    have c : i < p k := by omega
    have := supp _ _ _ a c (by omega) (by omega)
    have := ordered b a; have := ordered b c; omega
  · funext i
    have endBound : start b i + b i ≤ w := by
      have d : (∑ k : Fin h, if k = i then b k else 0) = b i := by simp
      unfold start
      rw [← d,← sum_add_distrib,← tot]
      apply sum_le_sum; intro k _
      by_cases e : k = i
      · subst k; simp
      · simp only [ite_eq_right e]; split <;> omega
    have eq : ((selected p).filter fun e => e.1 = i) =
        (univ.filter fun j : Fin w => InBlock b i j.val).image (fun j => (i,j)) := by
      ext ⟨a,j⟩; simp [selected_mem,iff']; grind
    have val : (univ.filter fun j : Fin w => InBlock b i j.val).image Fin.val =
        Ico (start b i) (start b i+b i) := by
      ext x; rw [mem_image,mem_Ico]
      constructor
      · rintro ⟨k,m,rfl⟩; exact (mem_filter.mp m).2
      · intro m; exact ⟨⟨x,by omega⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
    unfold rows
    rw [eq,card_image_of_injective _ (fun j k e => congrArg Prod.snd e),
      ← card_image_of_injective _ Fin.val_injective,val,Nat.card_Ico]; omega

def mask (Y : Grid h w) (k : ℕ) (j : Fin w) : ℕ := if cols Y j ≤ k then 1 else 0
def number (Y : Grid h w) (k : ℕ) := ∑ j, if cols Y j = k then 1 else 0
def Small (Y : Grid h w) := ∀ j, 1 ≤ cols Y j ∧ cols Y j ≤ 3

theorem mask_step (Y : Grid h w) (k : ℕ) : UnitStep (pre (mask Y k)) :=
  pre_step (by intro j; unfold mask; split <;> omega)

theorem width_count (Y : Grid h w) (A : Small Y) :
    pre (mask Y 2) w - pre (mask Y 2) 0 + number Y 3 = w := by
  simp only [pre,Fin.isLt,ite_true,Nat.not_lt_zero,ite_false,sum_const_zero,Nat.sub_zero,number]
  rw [← sum_add_distrib]
  have eq (j : Fin w) (_ : j ∈ univ) : mask Y 2 j + (if cols Y j = 3 then 1 else 0) = 1 := by
    have := A j; unfold mask; split_ifs <;> omega
  rw [sum_congr rfl eq]; simp

theorem quota_sum (Y : Grid h w) (A : Small Y) :
    ∑ i, rows Y i = w + number Y 2 + 2 * number Y 3 := by
  have massEq : (∑ i, rows Y i) = ∑ j, cols Y j := by
    have t := total_mass Y
    unfold mass at t
    exact_mod_cast t
  rw [massEq]
  have eq (j : Fin w) (_ : j ∈ univ) : cols Y j = 1 + (if cols Y j = 2 then 1 else 0) +
      2 * (if cols Y j = 3 then 1 else 0) := by have := A j; split_ifs <;> omega
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← mul_sum]; simp [number]

theorem row_width (Y : Grid h w) (i : Fin h) : rows Y i ≤ w := by
  have sub : (Y.filter fun e => e.1 = i) ⊆ univ.image (fun j : Fin w => (i,j)) := by
    rintro ⟨k,j⟩ m
    have e : k = i := (mem_filter.mp m).2
    exact mem_image.mpr ⟨j,mem_univ _,by rw [e]⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

def dataOf (Y : Grid h w) (A : Small Y) : Data h where
  w := w
  u := rows Y
  d := number Y 2
  t := number Y 3
  S := pre (mask Y 1)
  N := pre (mask Y 2)
  bound := row_width Y
  total := quota_sum Y A
  count := width_count Y A
  su := mask_step Y 1
  nu := mask_step Y 2
  nested := by
    intro b i; rw [amount,amount]
    apply sum_le_sum; intro j _; unfold mask; split_ifs <;> omega
  diff := by
    intro b _ i; rw [amount,amount,number,← sum_add_distrib]
    apply sum_le_sum; intro j _; unfold mask; split_ifs <;> omega
  missed := by
    intro b tot i
    have eq (r : Fin h) : used (pre (mask Y 2)) b r ≤ b r := bounded (mask_step Y 2) b r
    have sum := sum_le_sum (s:=univ.erase i) (fun r _ => eq r)
    have m := sum_erase_add univ b (mem_univ i)
    have n := sum_erase_add univ (used (pre (mask Y 2)) b) (mem_univ i)
    rw [telescope (mask_step Y 2),tot] at n
    have := width_count Y A; omega

theorem block_credit (Y : Grid h w) {b : Lengths h} {p : Fin w → Fin h}
    (hp : ∀ j i, InBlock b i j.val ↔ p j = i) (i : Fin h) (k : ℕ) :
    credit Y p k i = (used (pre (mask Y k)) b i : ℤ) := by
  rw [amount,credit,Nat.cast_sum]
  apply sum_congr rfl; intro j _
  simp only [hp,mask]; split_ifs <;> simp_all

theorem bases (Y : Grid h w) (A : Small Y) :
    base Y 1 = (number Y 2 : ℤ) + number Y 3 ∧
    base Y 2 = (number Y 2 : ℤ) + 2 * number Y 3 := by
  unfold base number
  simp only [Nat.cast_sum,mul_sum,← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro j _ <;> have := A j <;> split_ifs <;> omega

/-- No completion or repair oracle is assumed. The input is an initial
contiguous block allocation satisfying caps and singleton quotas only. -/
theorem nonhard_word (Y : Grid h w) (A : Small Y) (nh : Nonhard (dataOf Y A))
    {b : Lengths h} (init : Legal (dataOf Y A) b) : Word Y := by
  obtain ⟨r,L,G⟩ := repair init nh
  obtain ⟨p,hp,steps,pr⟩ := realize (w:=w) L.total L.support
  have sel : ∃ X, selected p ⊆ X ∧ rows X = rows Y ∧ cols X = cols Y := by
    apply (selected_hall Y p A).mpr
    refine ⟨by rw [pr]; exact L.cap,?_,?_⟩
    · intro i; rw [block_credit Y hp, (bases Y A).1]
      have s := L.single i
      simp only [dataOf] at s
      omega
    · intro i j d
      unfold residual
      rw [block_credit Y hp,block_credit Y hp,(bases Y A).2]
      have a := G i j d
      simp only [x,dataOf] at a
      omega
  obtain ⟨X,m,u,v⟩ := sel
  exact ⟨X,u,v,p,fun j => m ((selected_mem _ _).mpr rfl),steps⟩

#print axioms nonhard_word
#print axioms realize
end Aporilume.Crossing.Blocks
