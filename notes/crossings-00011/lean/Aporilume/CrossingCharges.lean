module

public import Aporilume.CrossingSlab

/-! Simultaneous accounting of transition costs and row visits. -/
@[expose] public section
namespace Aporilume.Crossing.Hard
open Finset Blocks
variable {h w : ℕ} {X : Grid h w} {a b : Fin h}

theorem charge_all {S : Finset ℕ} {c : ℕ → Bool} (f : ℕ → ℕ) (k : ℕ → ℕ → ℕ)
    (pay : ∀ n, 0 < f n → ∃ p ∈ switches S c, n ∈ gapSet p ∧ (∑ j ∈ gapSet p, f j) ≤ k p.1 p.2) :
    ∀ w, (∑ n ∈ range w, f n) ≤ ∑ p ∈ switches S c, k p.1 p.2 := by
  intro w
  let E := switches S c
  let T := E.filter fun p => (∑ j ∈ gapSet p, f j) ≤ k p.1 p.2
  have sub : T ⊆ switches S c := filter_subset _ _
  have dis : Set.PairwiseDisjoint (↑T) gapSet := by
    intro p hp q hq ne
    have := separate (sub hp) (sub hq) ne
    apply disjoint_left.mpr; intro j m n
    unfold gapSet at m n; rw [mem_Ioo] at m n; omega
  calc
    _ = ∑ n ∈ (range w).filter (fun n => 0 < f n), f n := by
      rw [sum_filter]; apply sum_congr rfl; intro n _; split <;> omega
    _ ≤ ∑ n ∈ T.biUnion gapSet, f n := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro n m; obtain ⟨p,hp,u,v⟩ := pay n (mem_filter.mp m).2
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,v⟩,u⟩
    _ ≤ ∑ p ∈ T, k p.1 p.2 := by rw [sum_biUnion dis]; exact sum_le_sum fun _ m => (mem_filter.mp m).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

def countAt (p : ℕ → Fin h) (i : Fin h) (n : ℕ) := if p n = i then 1 else 0
def outCost (X : Grid h w) (a b : Fin h) (p : ℕ → Fin h) (n : ℕ) :=
  if p n = a ∨ p n = b then 0 else cost X n

structure Plan (X : Grid h w) (a b : Fin h) (p : ℕ → Fin h) : Prop where
  step : Route p
  labels : ∀ n ∈ remaining X a b, p n = anchor a b (color X a n)
  paid : (∑ n ∈ range w, outCost X a b p n) ≤ ∑ n ∈ range w, eps X a b n
  cap : ∀ i, i ≠ a → i ≠ b → (∑ n ∈ range w, countAt p i n) ≤ rows X i

theorem inside {n x y s g : ℕ} (xs : x < s) (sy : s+g ≤ y) (m : n ∈ Ico s (s+g)) : n ∈ Ioo x y := by
  rw [mem_Ico] at m; rw [mem_Ioo]; omega

theorem plan (P : Walk X) (A : Small X) (ab : a < b) (gpos : 0 < (midRows a b).card)
    (ha : number X 2 + number X 3 < rows X a) : ∃ p, Plan X a b p := by
  let S := remaining X a b
  let c := color X a
  let g := (midRows a b).card
  have sub : S ⊆ marks X a b := filter_subset _ _
  have sw : ∀ i ∈ S, i < w := fun i m => (mark_info X a b (sub m)).1
  have ne : S.Nonempty := by
    have u := kept_quota X a b A ab true
    simp only [anchor,ite_true] at u
    exact (card_pos.mp (by omega : 0 < ((remaining X a b).filter fun n => color X a n = true).card)).mono (filter_subset _ _)
  have fund : Routes S c g (cost X) (eps X a b) := by
    intro x y m
    obtain ⟨⟨u,v,l,_⟩,d⟩ := switch_iff.mp m
    obtain ⟨room,i,j,o,xi,jy,_⟩ := extend_gap (marks X a b) c (budgets X a b) g
      (fun _ _ m => (slab_budget P A ab gpos m).1) u v l d
    exact (slab_budget P A ab gpos o).2.2 x y xi jy room
  have dist : a.val+g+1=b.val := by have := mid_card a b ab; unfold g; omega
  obtain ⟨p,step,hit,_,_,inner⟩ := interpolate S c a b g (cost X) (eps X a b) dist fund ne
  refine ⟨p,step,hit,?_,?_⟩
  · apply le_trans _ (disjoint_budget S c (eps X a b) sw)
    apply charge_all (S:=S) (c:=c) _ (fun i j => ∑ n ∈ Ioo i j, eps X a b n)
    intro n hn
    have out : p n ≠ a ∧ p n ≠ b := by unfold outCost at hn; split at hn <;> grind
    obtain ⟨_,x,y,s,m,l,r,u,costle,win,_⟩ := inner n out.1 out.2
    refine ⟨(x,y),m,inside l r u,le_trans ?_ costle⟩
    change (∑ k ∈ Ioo x y, outCost X a b p k) ≤ _
    have eq (k : ℕ) : outCost X a b p k = if ¬(p k = a ∨ p k = b) then cost X k else 0 := by
      unfold outCost; split_ifs <;> tauto
    simp_rw [eq]
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro k hk; obtain ⟨km,no⟩ := mem_filter.mp hk
    exact win k km (fun e => no (.inl e)) (fun e => no (.inr e))
  · intro i ia ib
    have enough (im : i ∈ midRows a b) : (switches S c).card ≤ rows X i := by
      apply le_trans (fewer_switches c sub)
      rw [← row_eq]
      apply le_trans _ (disjoint_budget (marks X a b) c (has X i) (w:=w) (fun _ m => (mark_info X a b m).1))
      have le (p : Mark) (hp : p ∈ switches (marks X a b) c) : 1 ≤ ∑ n ∈ gapSet p, has X i n :=
        (slab_budget P A ab gpos hp).2.1 i im
      simpa using sum_le_sum le
    by_cases active : ∃ n, p n = i
    · obtain ⟨j,e⟩ := active
      have im := (inner j (e ▸ ia) (e ▸ ib)).1
      rw [e] at im
      apply le_trans _ (enough (mem_filter.mpr ⟨mem_univ _,by unfold Between at im; constructor <;> omega⟩))
      have bd := charge_all (S:=S) (c:=c) (countAt p i) (fun _ _ => 1)
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at bd
      apply bd _ w
      intro n hn
      have en : p n = i := by unfold countAt at hn; split at hn <;> grind
      obtain ⟨_,x,y,s,m,l,r,u,_,_,uniq⟩ := inner n (by rw [en]; exact ia) (by rw [en]; exact ib)
      refine ⟨(x,y),m,inside l r u,?_⟩
      change (∑ k ∈ Ioo x y, countAt p i k) ≤ 1
      rw [sum_eq_single_of_mem n (inside l r u)]
      · simp [countAt,en]
      · intro k km kn
        have diff : p k ≠ i := fun e => kn (uniq k km (e.trans en.symm))
        simp [countAt,diff]
    · push Not at active; simp [countAt,active]

#print axioms plan
end Aporilume.Crossing.Hard
