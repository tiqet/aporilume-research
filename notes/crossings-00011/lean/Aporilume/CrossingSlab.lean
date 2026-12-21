module

public import Aporilume.CrossingLedger

/-! Sections 5: from arbitrary walks to charged transition windows. -/
@[expose] public section
namespace Aporilume.Crossing.Hard
open Finset Blocks
variable {h w : ℕ} (X : Grid h w) (a b : Fin h)

def boundaries := switches (marks X a b) (color X a)
def budgets (p : Mark) (z : Bool) := ∑ n ∈ gapSet p, miss X (anchor a b z) n
def remaining := kept (marks X a b) (color X a) (budgets X a b)

theorem mark_info {n : ℕ} (m : n ∈ marks X a b) : n < w ∧ v X n = 1 ∧
    ∀ i ∈ Z X n, i = anchor a b (color X a n) := by
  obtain ⟨nm,one,ab⟩ := mem_filter.mp m
  refine ⟨mem_range.mp nm,one,fun i hi => ?_⟩
  have mx : anchor a b (color X a n) ∈ Z X n := by
    unfold anchor color; by_cases e : a ∈ Z X n <;> simp [e]; tauto
  exact card_le_one.mp (le_of_eq one) i hi _ mx

theorem kept_quota (A : Small X) (ab : a < b) (z : Bool) :
    rows X (anchor a b z) ≤ number X 2 + number X 3 +
      ((remaining X a b).filter fun n => color X a n = z).card := by
  have sub : ((range w).filter fun n => v X n = 1 ∧ anchor a b z ∈ Z X n) ⊆
      (marks X a b).filter fun n => color X a n = z := by
    intro n mn
    obtain ⟨r,o,m⟩ := mem_filter.mp mn
    have l : n ∈ marks X a b := mem_filter.mpr ⟨r,o,by unfold anchor at m; split at m <;> tauto⟩
    have e := (mark_info X a b l).2.2 _ m
    exact mem_filter.mpr ⟨l,by cases z <;> cases f : color X a n <;> simp [anchor,f,ab.ne,ab.ne.symm] at e ⊢⟩
  have s := singles X A (anchor a b z)
  have q := quota (marks X a b) (color X a) (budgets X a b) z
  have r := disjoint_budget (marks X a b) (color X a) (miss X (anchor a b z))
    (w:=w) (fun _ m => (mark_info X a b m).1)
  unfold remaining budgets; unfold budgets at q; have := card_le_card sub; omega

variable {X a b}

theorem extract (P : Walk X) (ab : a < b) (gpos : 0 < (midRows a b).card)
    {x y : ℕ} (m : (x,y) ∈ boundaries X a b) :
    ∃ s t, x < s ∧ s ≤ t ∧ t ≤ y ∧
      (∀ j ∈ Ico s t, 1 ≤ ∑ i ∈ midRows a b, has X i j) ∧
      ∀ i ∈ midRows a b, 1 ≤ ∑ j ∈ Ico s t, has X i j := by
  obtain ⟨⟨mx,my,xy,_⟩,dif⟩ := switch_iff.mp m
  obtain ⟨xw,_,lx⟩ := mark_info X a b mx
  obtain ⟨yw,_,ly⟩ := mark_info X a b my
  let l := anchor a b (color X a x)
  let r := anchor a b (color X a y)
  have bt (i : ℕ) : Between l.val i r.val ↔ a.val < i ∧ i < b.val := by
    unfold l r anchor Between
    cases e : color X a x <;> cases f : color X a y <;> simp [e,f] at dif ⊢ <;> omega
  have g := mid_card a b ab
  have gx : ∃ i, Between l.val i r.val := ⟨a.val+1,(bt _).mpr (by omega)⟩
  obtain ⟨s,t,ls,st,ty,each,all⟩ := extract_interval P ⟨x,xw⟩ ⟨y,yw⟩ l r xy gx
    (fun i mi => lx i ((zmem X i ⟨x,xw⟩).mpr mi)) (fun i mi => ly i ((zmem X i ⟨y,yw⟩).mpr mi))
  change t < y at ty
  refine ⟨s,t+1,ls,by omega,by omega,?_,?_⟩
  · intro j jm; rw [mem_Ico] at jm
    obtain ⟨⟨i,k⟩,e,eq,d⟩ := each j (mem_Icc.mpr ⟨jm.1,by omega⟩)
    change k.val = j at eq; subst j
    have hi : i ∈ midRows a b := mem_filter.mpr ⟨mem_univ _,(bt _).mp d⟩
    exact le_trans (by simp [has,zmem,e] : 1 ≤ has X i k.val)
      (single_le_sum (f:=fun i => has X i k.val) (fun _ _ => Nat.zero_le _) hi)
  · intro i im
    obtain ⟨⟨r,k⟩,e,eq,z⟩ := all i.val ((bt _).mpr (mem_filter.mp im).2)
    have eq' : r = i := Fin.ext eq; subst r
    have km : k.val ∈ Ico s (t+1) := mem_Ico.mpr ⟨(mem_Icc.mp z).1,Nat.lt_succ_of_le (mem_Icc.mp z).2⟩
    exact le_trans (by simp [has,zmem,e] : 1 ≤ has X i k.val)
      (single_le_sum (fun _ _ => Nat.zero_le _) km)

theorem slab_budget (P : Walk X) (A : Small X) (ab : a < b) (gpos : 0 < (midRows a b).card)
    {x y : ℕ} (m : (x,y) ∈ boundaries X a b) :
    (midRows a b).card + x + 1 ≤ y + budgets X a b (x,y) (color X a x) + budgets X a b (x,y) (color X a y) ∧
    (∀ i ∈ midRows a b, 1 ≤ ∑ j ∈ Ioo x y, has X i j) ∧
    ∀ l r, l ≤ x → y ≤ r → l+1+(midRows a b).card ≤ r →
      ∃ s, l < s ∧ s+(midRows a b).card ≤ r ∧
        (∑ j ∈ Ico s (s+(midRows a b).card), cost X j) ≤ ∑ j ∈ Ioo l r, eps X a b j := by
  obtain ⟨s,t,xs,st,ty,each,all⟩ := extract P ab gpos m
  obtain ⟨⟨_,my,xy,_⟩,dif⟩ := switch_iff.mp m
  have yw := (mark_info X a b my).1
  have sub : Ico s t ⊆ Ioo x y := by intro n hn; rw [mem_Ico] at hn; rw [mem_Ioo]; omega
  have total : (midRows a b).card ≤ ∑ j ∈ Ico s t, ∑ i ∈ midRows a b, has X i j := by
    rw [sum_comm]; simpa using sum_le_sum all
  have lim (j) (m : j ∈ Ico s t) : v X j ≤ 3 := by
    have jw := (mem_Ioo.mp (sub m)).2.trans yw
    exact (col_eq X ⟨j,jw⟩).le.trans (A _).2
  constructor
  · have le (j) (jm : j ∈ Ico s t) : (∑ i ∈ midRows a b, has X i j) ≤ 1 + miss X a j + miss X b j := by
      have := outside_count X a b ab j; have := lim j jm
      unfold miss; split <;> omega
    have bound := total.trans (sum_le_sum le)
    rw [sum_add_distrib,sum_add_distrib] at bound
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.card_Ico] at bound
    have ea := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => Nat.zero_le (miss X a j))
    have eb := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => Nat.zero_le (miss X b j))
    unfold budgets gapSet anchor
    cases e : color X a x <;> cases f : color X a y <;> simp [e,f] at dif ⊢ <;> omega
  refine ⟨fun i mi => (all i mi).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)),?_⟩
  intro l r lo hi room
  have paid (j) (jm : j ∈ Ico s t) : cost X j ≤ eps X a b j := by
    have := each j jm; have := outside_count X a b ab j
    unfold cost eps; split <;> omega
  have pay := sum_le_sum paid
  have le (j) (jm : j ∈ Ico s t) : (∑ i ∈ midRows a b, has X i j) + cost X j ≤ 1 + eps X a b j := by
    have := outside_count X a b ab j; have := lim j jm
    unfold cost eps; split <;> omega
  have bound := sum_le_sum le
  rw [sum_add_distrib,sum_add_distrib] at bound
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.card_Ico] at bound
  have bigger : Ico s t ⊆ Ioo l r := by intro j m; have := mem_Ioo.mp (sub m); rw [mem_Ioo]; omega
  have large := sum_le_sum_of_subset_of_nonneg bigger (fun j _ _ => Nat.zero_le (eps X a b j))
  exact paid_window (l+1) r s t _ _ _ (by omega) (by omega) room
    (fun i => by unfold cost; split <;> omega) (pay.trans large) (by omega)

#print axioms slab_budget
end Aporilume.Crossing.Hard
