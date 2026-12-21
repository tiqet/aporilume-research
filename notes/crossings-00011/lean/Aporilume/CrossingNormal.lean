module

public import Aporilume.CrossingInitial

/-! Sections 6 and 8: connect walks, allocations and compatible grids. -/
@[expose] public section
namespace Aporilume.Crossing.Blocks
open Finset
variable {h w : ℕ} {Y : Grid h w}

theorem single_total (A : Small Y) : pre (mask Y 1) w + (number Y 2 + number Y 3) = w := by
  simp only [pre,Fin.isLt,ite_true,number,← sum_add_distrib]
  have eq (j : Fin w) (_ : j ∈ univ) : mask Y 1 j +
      ((if cols Y j = 2 then 1 else 0) + (if cols Y j = 3 then 1 else 0)) = 1 := by
    have := A j; unfold mask; split_ifs <;> omega
  rw [sum_congr rfl eq]; simp

theorem mass_count (X : Grid h w) (J : Finset (Fin h)) :
    ∑ i ∈ J, rows X i = (X.filter fun e => e.1 ∈ J).card := by
  have t := group_count Prod.fst (fun i => if i ∈ J then (1 : ℤ) else 0) X
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at t
  rw [show (univ.filter fun i => i ∈ J) = J by ext; simp] at t
  unfold rows; exact_mod_cast t.symm

theorem barrier_region (A : Small Y) (P : Barrier Y) : ∃ J, Region (dataOf Y A) J := by
  obtain ⟨X,r,c,⟨p⟩⟩ := P
  let J := (Icc 0 p.n).image p.row
  have col (j : Fin w) : ∃ i ∈ J, (i,j) ∈ X := by
    have := p.finish
    obtain ⟨k,m,e⟩ := hits (l:=0) (r:=p.n) p.cs le_rfl (Nat.zero_le _) j.val
      (by simp [p.start]) (by omega)
    exact ⟨p.row k,mem_image.mpr ⟨k,m,rfl⟩,by rw [← Fin.ext e]; exact p.zero k (mem_Icc.mp m).2⟩
  refine ⟨J,?_,?_,?_,?_⟩
  · intro i im
    obtain ⟨k,m,rfl⟩ := mem_image.mp im
    change 0 < rows Y _
    rw [← r]; exact card_pos.mpr ⟨_,mem_filter.mpr ⟨p.zero k (mem_Icc.mp m).2,rfl⟩⟩
  · intro i j k ij jk im km
    obtain ⟨l,u,_,eq⟩ := interval_image p.rs le_rfl (Nat.zero_le p.n)
    have iff' (a : Fin h) : a ∈ J ↔ l ≤ a.val ∧ a.val ≤ u := by
      rw [← mem_Icc,← eq]
      simp only [J,mem_image,Fin.val_inj]
    rw [iff'] at im km ⊢; omega
  · change w ≤ ∑ i ∈ J, rows Y i
    rw [← r,mass_count]
    choose f hf m using col
    have sub : (univ.image fun j => (f j,j)) ⊆ X.filter fun e => e.1 ∈ J := by
      intro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨m j,hf j⟩
    have := card_le_card sub
    rw [card_image_of_injective _ (fun j k e => congrArg Prod.snd e)] at this
    simpa using this
  · intro i hi
    change number Y 2 + number Y 3 < rows Y i at hi
    by_contra no
    let T := univ.filter fun j => 1 < cols Y j
    have t : T.card = number Y 2 + number Y 3 := by
      unfold number T
      rw [← sum_add_distrib,show (univ.filter fun j => 1 < cols Y j).card =
        ∑ j, if 1 < cols Y j then 1 else 0 by simp]
      apply sum_congr rfl; intro j _; have := A j; split_ifs <;> omega
    have sub : (X.filter fun e => e.1 = i) ⊆ T.image (fun j => (i,j)) := by
      rintro ⟨a,j⟩ m
      obtain ⟨z,e⟩ := mem_filter.mp m
      change a = i at e; subst a
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      by_contra! low
      obtain ⟨b,bj,bz⟩ := col j
      rw [← c] at low
      exact no ((singleton_unique low bz z) ▸ bj)
    have lim : rows X i ≤ T.card := (card_le_card sub).trans card_image_le
    rw [r,t] at lim; omega

theorem region_word (A : Small Y) (hw : 0 < w) (nh : Nonhard (dataOf Y A))
    {J} (R : Region (dataOf Y A) J) : Word Y := by
  obtain ⟨b,L⟩ := initial R nh hw (by simp [dataOf,pre]) (single_total A)
  exact nonhard_word Y A nh L

theorem normalize_nonhard (A : Small Y) (hw : 0 < w) (nh : Nonhard (dataOf Y A)) :
    Barrier Y ↔ Word Y := by
  refine ⟨?_,word_barrier hw⟩
  intro p
  obtain ⟨J,R⟩ := barrier_region A p
  exact region_word A hw nh R

theorem nonhard_two {D : Data h} {J} (R : Region D J) (t : D.t = 0) : Nonhard D := by
  intro a b d ha hb _
  let M := univ.filter fun i => min a b < i ∧ i < max a b
  have sub : M ⊆ (univ.erase a).erase b := by
    intro i im; simp only [M,mem_filter,min_lt_iff,lt_max_iff] at im
    simp; omega
  have pos (i) (m : i ∈ M) : 1 ≤ D.u i := by
    have aJ := R.heavy a ha; have bJ := R.heavy b hb
    simp only [M,mem_filter,min_lt_iff,lt_max_iff] at m
    rcases lt_or_gt_of_ne d with ab|ba
    · exact R.pos _ (R.convex a i b (by omega) (by omega) aJ bJ)
    · exact R.pos _ (R.convex b i a (by omega) (by omega) bJ aJ)
  have l := sum_le_sum pos
  simp at l
  have e := sum_erase_add univ D.u (mem_univ a)
  have f := sum_erase_add (univ.erase a) D.u (by simp [d.symm] : b ∈ univ.erase a)
  have z := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (D.u i))
  have := D.total
  change D.u a + D.u b + M.card ≤ _
  omega

theorem two_characterization (A : Small Y) (hw : 0 < w) (two : ∀ j, cols Y j ≤ 2) :
    Barrier Y ↔ ∃ J, Region (dataOf Y A) J := by
  refine ⟨barrier_region A,?_⟩
  rintro ⟨J,R⟩
  have t : number Y 3 = 0 := sum_eq_zero fun j _ => by have := two j; split <;> omega
  exact word_barrier hw (region_word A hw (nonhard_two R t) R)

#print axioms normalize_nonhard
#print axioms two_characterization
end Aporilume.Crossing.Blocks
