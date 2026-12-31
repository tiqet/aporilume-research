import Aporilume.SeqPAV.Variable

open Aporilume.SeqPAV Aporilume.SeqPAV.Cap Finset Filter Topology

-- Use the actual legal prefix and unpack the finite output, not merely an upper bound.
example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C}
    {c : ℕ → C} {h r m B : ℕ} (a : Legal E c h)
    (b : ∀ i, 0 < E.weight i → hits E c i 0 h ≤ r)
    (pos : 0 < (h : ℝ) * score E c (h-1) (c (h-1)) / mass E)
    (hr : 1 ≤ r) (hm : 2 ≤ m)
    (hs : (r:ℝ) < H (m-1)) (hb : 3 < B)
    (ht : H (m-1) / (H (m-1)-r) < (B:ℝ)-2) :
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D) (_ : DecidableEq D)
      (F : Election J D) (d : ℕ → D) (k : ℕ), Legal F d k ∧
      (∀ j, 0 < F.weight j → hits F d j 0 k ≤ m) ∧
      ((h:ℝ) * gain E c (h-1) / mass E) / (1-(H (m-1)*((B:ℝ)-3)/((r:ℝ)*((B:ℝ)-2))-1)*((B:ℝ)-1)/(B:ℝ)^m) ≤
        (k:ℝ) * gain F d (k-1) / mass F := by
  obtain ⟨_,⟨J,D,fj,fd,dc,F,d,k,u,v,rfl⟩,le⟩ := Variable.conversion hr hm hs hb ht a b pos
  exact ⟨J,D,fj,fd,dc,F,d,k,u,v,le⟩

example {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1)) :
    ∃ B : ℕ, 3 < B ∧ H (m-1) / (H (m-1)-r) < (B:ℝ)-2 ∧
      ∀ {I C : Type} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C} {h : ℕ},
        Legal E c h → capped r E c h → 0 < ratio E c h →
        ∃ x, Att m x ∧ ratio E c h / (1-Variable.delta r m B) ≤ x := by
  obtain ⟨B,hb,ht⟩ := Variable.chooseBase hs
  refine ⟨B,hb,ht,?_⟩
  intros
  apply Variable.conversion hr hm hs hb ht <;> assumption

example {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : (r:ℝ) < H (m-1)) :
    Cr r < Cr m := Variable.strict hr hm hs

example : Cr 2 < Cr 5 := Variable.strict (by decide) (by decide) Variable.at28.2.1

#check Aporilume.SeqPAV.Cap.Variable.epsilon
#print axioms Aporilume.SeqPAV.Cap.Variable.epsilon
#check Aporilume.SeqPAV.Cap.Variable.delta
#print axioms Aporilume.SeqPAV.Cap.Variable.delta
#check Aporilume.SeqPAV.Cap.Variable.larger
#print axioms Aporilume.SeqPAV.Cap.Variable.larger
#check Aporilume.SeqPAV.Cap.Variable.chooseBase
#print axioms Aporilume.SeqPAV.Cap.Variable.chooseBase
#check Aporilume.SeqPAV.Cap.Variable.bounds
#print axioms Aporilume.SeqPAV.Cap.Variable.bounds
#check Aporilume.SeqPAV.Cap.Variable.Partition
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition
#check Aporilume.SeqPAV.Cap.Variable.Partition.D
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.D
#check Aporilume.SeqPAV.Cap.Variable.Partition.InBand
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.InBand
#check Aporilume.SeqPAV.Cap.Variable.Partition.theta
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.theta
#check Aporilume.SeqPAV.Cap.Variable.Partition.loss
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.loss
#check Aporilume.SeqPAV.Cap.Variable.prefixCut
#print axioms Aporilume.SeqPAV.Cap.Variable.prefixCut
#check Aporilume.SeqPAV.Cap.Variable.makePartition
#print axioms Aporilume.SeqPAV.Cap.Variable.makePartition
#check Aporilume.SeqPAV.Cap.Variable.Partition.cut_le
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.cut_le
#check Aporilume.SeqPAV.Cap.Variable.Partition.band_exists
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.band_exists
#check Aporilume.SeqPAV.Cap.Variable.Partition.Dpos
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.Dpos
#check Aporilume.SeqPAV.Cap.Variable.Partition.delta_pos
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.delta_pos
#check Aporilume.SeqPAV.Cap.Variable.Partition.theta_pos
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.theta_pos
#check Aporilume.SeqPAV.Cap.Variable.Partition.spent
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.spent
#check Aporilume.SeqPAV.Cap.Variable.Partition.telescope
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.telescope
#check Aporilume.SeqPAV.Cap.Variable.Partition.budget_lt
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.budget_lt
#check Aporilume.SeqPAV.Cap.Variable.Partition.budget
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.budget
#check Aporilume.SeqPAV.Cap.Variable.Partition.loss_eq
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.loss_eq
#check Aporilume.SeqPAV.Cap.Variable.Partition.loss_le
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.loss_le
#check Aporilume.SeqPAV.Cap.Variable.Partition.per_cut
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.per_cut
#check Aporilume.SeqPAV.Cap.Variable.Partition.saving
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.saving
#check Aporilume.SeqPAV.Cap.Variable.productPop
#print axioms Aporilume.SeqPAV.Cap.Variable.productPop
#check Aporilume.SeqPAV.Cap.Variable.Partition.removal
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.removal
#check Aporilume.SeqPAV.Cap.Variable.Partition.repaired
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.repaired
#check Aporilume.SeqPAV.Cap.Variable.Partition.last
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.last
#check Aporilume.SeqPAV.Cap.Variable.replicateBands
#print axioms Aporilume.SeqPAV.Cap.Variable.replicateBands
#check Aporilume.SeqPAV.Cap.Variable.improve
#print axioms Aporilume.SeqPAV.Cap.Variable.improve
#check Aporilume.SeqPAV.Cap.Variable.conversion
#print axioms Aporilume.SeqPAV.Cap.Variable.conversion
#check Aporilume.SeqPAV.Cap.Variable.uniform
#print axioms Aporilume.SeqPAV.Cap.Variable.uniform
#check Aporilume.SeqPAV.Cap.Variable.strict
#print axioms Aporilume.SeqPAV.Cap.Variable.strict
#check Aporilume.SeqPAV.Cap.Variable.harmonicFour
#print axioms Aporilume.SeqPAV.Cap.Variable.harmonicFour
#check Aporilume.SeqPAV.Cap.Variable.boundary
#print axioms Aporilume.SeqPAV.Cap.Variable.boundary
#check Aporilume.SeqPAV.Cap.Variable.at28
#print axioms Aporilume.SeqPAV.Cap.Variable.at28
#check Aporilume.SeqPAV.Cap.Variable.twoFive
#print axioms Aporilume.SeqPAV.Cap.Variable.twoFive
#check Aporilume.SeqPAV.Cap.Variable.conversion28
#print axioms Aporilume.SeqPAV.Cap.Variable.conversion28
#check Aporilume.SeqPAV.Cap.Variable.four
#print axioms Aporilume.SeqPAV.Cap.Variable.four
#check Aporilume.SeqPAV.Cap.Variable.conversionFour
#print axioms Aporilume.SeqPAV.Cap.Variable.conversionFour
#check Aporilume.SeqPAV.Cap.Variable.recoverS
#print axioms Aporilume.SeqPAV.Cap.Variable.recoverS
#check Aporilume.SeqPAV.Cap.Variable.Partition.base
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.base
#check Aporilume.SeqPAV.Cap.Variable.Partition.cut
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.cut
#check Aporilume.SeqPAV.Cap.Variable.Partition.start
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.start
#check Aporilume.SeqPAV.Cap.Variable.Partition.finish
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.finish
#check Aporilume.SeqPAV.Cap.Variable.Partition.maximal
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.maximal
#check Aporilume.SeqPAV.Cap.Variable.Partition.inc
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.inc
#check Aporilume.SeqPAV.Cap.Variable.Partition.pos
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.pos
#check Aporilume.SeqPAV.Cap.Variable.Partition.growth
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.growth
#check Aporilume.SeqPAV.Cap.Variable.Partition.large
#print axioms Aporilume.SeqPAV.Cap.Variable.Partition.large
