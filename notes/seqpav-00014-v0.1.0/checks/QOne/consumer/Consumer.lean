import Aporilume.SeqPAV.Q1

open Aporilume.SeqPAV Aporilume.SeqPAV.Cap Aporilume.SeqPAV.Cap.Q1 Finset

-- Use the unprojected ratio, any J, and arbitrary universes. Unpack the output.
example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C}
    {c : ℕ → C} {h J k t r : ℕ} {U : ℝ} (a : Legal E c h)
    (b : ∀ i, 0 < E.weight i → hits E c i 0 h ≤ r) (pos : 0 < ratio E c h)
    (jp : 0 < J) (hr : 1 ≤ r) (cap : r < k+t) (ub : Cr r ≤ U ∧ U ≤ 2) :
    ∃ V p, Pop (h*J) r V p ∧ Ordered (h*J) p ∧ 0 < V ∧
      (∀ i < h*J, p i i = gain E c (i/J) / gain E c (h-1)) ∧
      ratio E c h ≤ ((h*J:ℕ):ℝ) / V ∧ ((h*J:ℕ):ℝ) / V ≤ Cr r ∧
      ∀ d : Cuts p (h*J) k t,
        let S := ∑ i ∈ range k, K p (d.cut (i+1)) / (1+(i:ℝ)) * (1/d.D i - 1/d.D (i+1))
        let den := K p (h*J) / d.D 0 + 1 - S/r
        0 < den ∧ ∃ (I' C' : Type) (_ : Fintype I') (_ : Fintype C') (_ : DecidableEq C')
          (F : Election I' C') (f : ℕ → C') (n : ℕ), Legal F f n ∧
          (∀ i, 0 < F.weight i → hits F f i 0 n ≤ k+t) ∧
          (1+(S/r+(t:ℝ)/(((k+t:ℕ):ℝ)*U)-1)/den) * ratio E c h ≤ ratio F f n := by
  obtain ⟨V,p,hp,o,v,_,diag,lo,hi,go⟩ := Q1.conversion a b pos jp hr cap ub.1
  refine ⟨V,p,hp,o,v,diag,lo,hi,?_⟩
  intro d
  obtain ⟨dp,_,⟨I',C',fi,fc,dc,F,f,n,l,c,rfl⟩,le⟩ := go d
  exact ⟨dp,I',C',fi,fc,dc,F,f,n,l,c,le⟩

-- Two tied unit singletons: one head and a full one-name suffix.
noncomputable section

private def tied : Mat := fun s u => 1 * unitScore {0} s u + 1 * unitScore {1} s u

private theorem zeroCount : count {0} 0 = 0 := by decide
private theorem oneCount : count {1} 1 = 0 := by decide

private def eqCuts : Cuts tied 2 1 1 where
  heads := by decide
  hits := by decide
  cut := id
  start := rfl
  finish := rfl
  inc := by intro i _; exact Nat.lt_succ_self _
  room := by decide
  pos := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> norm_num [width,K,sum_range_succ,tied,unitScore,oneCount,zeroCount]
  mono := by
    intro i hi
    have : i = 0 := by omega
    subst i
    norm_num [width,K,sum_range_succ,tied,unitScore,oneCount,zeroCount]

example : eqCuts.g 1 1 = 1/2 ∧ eqCuts.L = 0 := by
  have e := eqCuts.lastScore
  norm_num [Cuts.n,Cuts.D,eqCuts,width,K,sum_range_succ,tied,unitScore,oneCount,zeroCount] at e
  exact ⟨e,by norm_num [Cuts.L,Cuts.D,eqCuts,width,K,sum_range_succ,tied,unitScore,oneCount,zeroCount]⟩

#check Aporilume.SeqPAV.Cap.Q1.width
#print axioms Aporilume.SeqPAV.Cap.Q1.width
#check Aporilume.SeqPAV.Cap.Q1.Cuts
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts
#check Aporilume.SeqPAV.Cap.Q1.Cuts.D
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.D
#check Aporilume.SeqPAV.Cap.Q1.Cuts.InBand
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.InBand
#check Aporilume.SeqPAV.Cap.Q1.Cuts.n
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.n
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tail
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tail
#check Aporilume.SeqPAV.Cap.Q1.Cuts.choices
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.choices
#check Aporilume.SeqPAV.Cap.Q1.Cuts.cut_le
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.cut_le
#check Aporilume.SeqPAV.Cap.Q1.Cuts.end_lt
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.end_lt
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tail_mem
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tail_mem
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tail_size
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tail_size
#check Aporilume.SeqPAV.Cap.Q1.Cuts.choices_pos
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.choices_pos
#check Aporilume.SeqPAV.Cap.Q1.Cuts.Dpos
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.Dpos
#check Aporilume.SeqPAV.Cap.Q1.Cuts.Dhead
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.Dhead
#check Aporilume.SeqPAV.Cap.Q1.Cuts.Dtail
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.Dtail
#check Aporilume.SeqPAV.Cap.Q1.Cuts.before
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.before
#check Aporilume.SeqPAV.Cap.Q1.Cuts.bandSet
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.bandSet
#check Aporilume.SeqPAV.Cap.Q1.Cuts.bandMem
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.bandMem
#check Aporilume.SeqPAV.Cap.Q1.Cuts.prob
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.prob
#check Aporilume.SeqPAV.Cap.Q1.Cuts.normalized
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.normalized
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tuples
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tuples
#check Aporilume.SeqPAV.Cap.Q1.Cuts.ballot
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.ballot
#check Aporilume.SeqPAV.Cap.Q1.Cuts.wt
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.wt
#check Aporilume.SeqPAV.Cap.Q1.Cuts.coord
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.coord
#check Aporilume.SeqPAV.Cap.Q1.Cuts.inHead
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.inHead
#check Aporilume.SeqPAV.Cap.Q1.Cuts.wtNonneg
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.wtNonneg
#check Aporilume.SeqPAV.Cap.Q1.Cuts.supported
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.supported
#check Aporilume.SeqPAV.Cap.Q1.Cuts.total
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.total
#check Aporilume.SeqPAV.Cap.Q1.Cuts.marginal
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.marginal
#check Aporilume.SeqPAV.Cap.Q1.Cuts.ballotCard
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.ballotCard
#check Aporilume.SeqPAV.Cap.Q1.Cuts.priorCount
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.priorCount
#check Aporilume.SeqPAV.Cap.Q1.Cuts.exchange
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.exchange
#check Aporilume.SeqPAV.Cap.Q1.Cuts.frequency
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.frequency
#check Aporilume.SeqPAV.Cap.Q1.Cuts.atoms
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.atoms
#check Aporilume.SeqPAV.Cap.Q1.Cuts.names
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.names
#check Aporilume.SeqPAV.Cap.Q1.Cuts.weight
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.weight
#check Aporilume.SeqPAV.Cap.Q1.Cuts.g
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.g
#check Aporilume.SeqPAV.Cap.Q1.Cuts.early
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.early
#check Aporilume.SeqPAV.Cap.Q1.Cuts.late
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.late
#check Aporilume.SeqPAV.Cap.Q1.Cuts.apart
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.apart
#check Aporilume.SeqPAV.Cap.Q1.Cuts.headSize
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.headSize
#check Aporilume.SeqPAV.Cap.Q1.Cuts.support
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.support
#check Aporilume.SeqPAV.Cap.Q1.Cuts.massProduct
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.massProduct
#check Aporilume.SeqPAV.Cap.Q1.Cuts.productPop
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.productPop
#check Aporilume.SeqPAV.Cap.Q1.Cuts.headColumn
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.headColumn
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tailColumn
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tailColumn
#check Aporilume.SeqPAV.Cap.Q1.Cuts.symmetric
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.symmetric
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tailMass
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tailMass
#check Aporilume.SeqPAV.Cap.Q1.Cuts.lastScore
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.lastScore
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tailAverage
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tailAverage
#check Aporilume.SeqPAV.Cap.Q1.Cuts.suffixBound
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.suffixBound
#check Aporilume.SeqPAV.Cap.Q1.Cuts.tail_iff
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.tail_iff
#check Aporilume.SeqPAV.Cap.Q1.Cuts.HeadLaw
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.HeadLaw
#check Aporilume.SeqPAV.Cap.Q1.Cuts.positive
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.positive
#check Aporilume.SeqPAV.Cap.Q1.Cuts.repair
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.repair
#check Aporilume.SeqPAV.Cap.Q1.Cuts.theta
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.theta
#check Aporilume.SeqPAV.Cap.Q1.Cuts.loss
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.loss
#check Aporilume.SeqPAV.Cap.Q1.Cuts.L
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.L
#check Aporilume.SeqPAV.Cap.Q1.Cuts.band_exists
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.band_exists
#check Aporilume.SeqPAV.Cap.Q1.Cuts.delta_pos
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.delta_pos
#check Aporilume.SeqPAV.Cap.Q1.Cuts.theta_pos
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.theta_pos
#check Aporilume.SeqPAV.Cap.Q1.Cuts.spent
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.spent
#check Aporilume.SeqPAV.Cap.Q1.Cuts.telescope
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.telescope
#check Aporilume.SeqPAV.Cap.Q1.Cuts.budget_lt
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.budget_lt
#check Aporilume.SeqPAV.Cap.Q1.Cuts.budget
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.budget
#check Aporilume.SeqPAV.Cap.Q1.Cuts.loss_eq
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.loss_eq
#check Aporilume.SeqPAV.Cap.Q1.Cuts.loss_le
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.loss_le
#check Aporilume.SeqPAV.Cap.Q1.Cuts.saving
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.saving
#check Aporilume.SeqPAV.Cap.Q1.Cuts.removal
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.removal
#check Aporilume.SeqPAV.Cap.Q1.Cuts.loss_tail
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.loss_tail
#check Aporilume.SeqPAV.Cap.Q1.Cuts.repaired
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.repaired
#check Aporilume.SeqPAV.Cap.Q1.Cuts.combine
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.combine
#check Aporilume.SeqPAV.Cap.Q1.Cuts.M
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.M
#check Aporilume.SeqPAV.Cap.Q1.Cuts.G
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.G
#check Aporilume.SeqPAV.Cap.Q1.Cuts.cap_bound
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.cap_bound
#check Aporilume.SeqPAV.Cap.Q1.Cuts.denominator
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.denominator
#check Aporilume.SeqPAV.Cap.Q1.Cuts.factor_bound
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.factor_bound
#check Aporilume.SeqPAV.Cap.Q1.Cuts.guarantee
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.guarantee
#check Aporilume.SeqPAV.Cap.Q1.replicate
#print axioms Aporilume.SeqPAV.Cap.Q1.replicate
#check Aporilume.SeqPAV.Cap.Q1.conversion
#print axioms Aporilume.SeqPAV.Cap.Q1.conversion
#check Aporilume.SeqPAV.Cap.Q1.Cuts.heads
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.heads
#check Aporilume.SeqPAV.Cap.Q1.Cuts.hits
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.hits
#check Aporilume.SeqPAV.Cap.Q1.Cuts.cut
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.cut
#check Aporilume.SeqPAV.Cap.Q1.Cuts.start
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.start
#check Aporilume.SeqPAV.Cap.Q1.Cuts.finish
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.finish
#check Aporilume.SeqPAV.Cap.Q1.Cuts.inc
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.inc
#check Aporilume.SeqPAV.Cap.Q1.Cuts.room
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.room
#check Aporilume.SeqPAV.Cap.Q1.Cuts.pos
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.pos
#check Aporilume.SeqPAV.Cap.Q1.Cuts.mono
#print axioms Aporilume.SeqPAV.Cap.Q1.Cuts.mono
