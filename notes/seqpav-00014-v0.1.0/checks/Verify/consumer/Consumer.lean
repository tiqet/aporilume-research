import Aporilume.SeqPAV.Cap

open Aporilume.SeqPAV Aporilume.SeqPAV.Cap Finset Filter Topology

-- Use the actual legal prefix and unpack the finite output, not merely an upper bound.
example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C}
    {c : ℕ → C} {h r m : ℕ} (a : Legal E c h)
    (b : ∀ i, 0 < E.weight i → hits E c i 0 h ≤ r)
    (pos : 0 < (h : ℝ) * score E c (h-1) (c (h-1)) / mass E)
    (hr : 1 ≤ r) (hm : 2 ≤ m)
    (hs : 4*(r:ℝ) ≤ ∑ j ∈ range (m-1), 1 / (1 + (j:ℝ))) :
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D) (_ : DecidableEq D)
      (F : Election J D) (d : ℕ → D) (k : ℕ), Legal F d k ∧
      (∀ j, 0 < F.weight j → hits F d j 0 k ≤ m) ∧
      ((h:ℝ) * gain E c (h-1) / mass E) / (1-3/(4:ℝ)^m) ≤
        (k:ℝ) * gain F d (k-1) / mass F := by
  obtain ⟨_,⟨J,D,fj,fd,dc,F,d,k,u,v,rfl⟩,le⟩ := conversionS hr hm hs a b pos
  exact ⟨J,D,fj,fd,dc,F,d,k,u,v,le⟩

example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}
    {h r m : ℕ} (a : Legal E c h) (b : capped r E c h) (pos : 0 < ratio E c h)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ)*H r ≤ H (m-1)) :
    ∃ x, Att m x ∧ ratio E c h / (1-3/(4:ℝ)^m) ≤ x := conversionR hr hm hs a b pos

example {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ) ≤ H (m-1)) :
    sSup {q | Att m q} ≤ sSup {q | ∃ n, Att n q} ∧
    Cr r / (1 - 3/(4:ℝ)^m) ≤ Cr m ∧ Cr r < Cr r / (1 - 3/(4:ℝ)^m) ∧
    3 / ((4:ℝ)^m-3) ≤ star - Cr r := theoremS hr hm hs

example {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 4*(r:ℝ)*H r ≤ H (m-1)) :
    Cr m ≤ star ∧ Cr r / (1 - 3/(4:ℝ)^m) ≤ Cr m ∧ Cr r < Cr r / (1 - 3/(4:ℝ)^m) ∧
    3 / ((4:ℝ)^m-3) ≤ star - Cr r := theoremR hr hm hs

example (r : ℕ) (hr : 1 ≤ r) : sSup {x | Att r x} < sSup {x | ∃ k, Att k x} :=
  separation r hr

example {I C : Type*} [Fintype I] [DecidableEq C] {E : Election I C} {c : ℕ → C}
    {h : ℕ} (a : Legal E c h) : (h:ℝ) * gain E c (h-1) / mass E < star := nonattainment a

example {J D : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (D n)]
    (e : ∀ n, Election (J n) (D n)) (c : ∀ n, ℕ → D n) (h : ℕ → ℕ)
    (a : ∀ n, Legal (e n) (c n) (h n))
    (lim : Tendsto (fun n => (h n:ℝ) * gain (e n) (c n) (h n-1) / mass (e n)) atTop (𝓝 star))
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ n in atTop, ∃ i, 0 < (e n).weight i ∧ r < hits (e n) (c n) i 0 (h n) :=
  eventual e c h a lim r hr

#check Aporilume.SeqPAV.Election
#check Aporilume.SeqPAV.Legal
#check Aporilume.SeqPAV.hits
#check Aporilume.SeqPAV.uniform
#check Aporilume.SeqPAV.Cap.ratio
#check Aporilume.SeqPAV.Cap.capped
#check Aporilume.SeqPAV.Cap.Att
#check Aporilume.SeqPAV.Cap.Cr
#check Aporilume.SeqPAV.Cap.star
#check Aporilume.SeqPAV.Cap.factor
#check Aporilume.SeqPAV.Cap.count
#check Aporilume.SeqPAV.Cap.unitScore
#check Aporilume.SeqPAV.Cap.H
#check Aporilume.SeqPAV.Cap.K
#check Aporilume.SeqPAV.Cap.Pop
#check Aporilume.SeqPAV.Cap.Bands
#check Aporilume.SeqPAV.Cap.Bands.theta
#check Aporilume.SeqPAV.Cap.Bands.loss
#check Aporilume.SeqPAV.Cap.harmonic_le
#check Aporilume.SeqPAV.Cap.K_atom
#check Aporilume.SeqPAV.Cap.Pop.mass_K
#check Aporilume.SeqPAV.Cap.Pop.cut
#check Aporilume.SeqPAV.Cap.Bands.telescope
#check Aporilume.SeqPAV.Cap.Bands.saving
#check Aporilume.SeqPAV.Cap.Bands.removal
#check Aporilume.SeqPAV.Cap.Bands.repaired
#check Aporilume.SeqPAV.Cap.factor_bounds
#check Aporilume.SeqPAV.Cap.cap_lt
#check Aporilume.SeqPAV.Cap.eligible
#check Aporilume.SeqPAV.Cap.att_bound
#check Aporilume.SeqPAV.Cap.one_att
#check Aporilume.SeqPAV.Cap.cap_mono
#check Aporilume.SeqPAV.Cap.cap_le_star
#check Aporilume.SeqPAV.Cap.cap_limit
#check Aporilume.SeqPAV.Cap.from_conversion
#check Aporilume.SeqPAV.Cap.project
#check Aporilume.SeqPAV.Cap.transport
#check Aporilume.SeqPAV.Cap.liftPop
#check Aporilume.SeqPAV.Cap.copies
#check Aporilume.SeqPAV.Cap.makeBands
#check Aporilume.SeqPAV.Cap.marker
#check Aporilume.SeqPAV.Cap.productPop
#check Aporilume.SeqPAV.Cap.spread
#check Aporilume.SeqPAV.Cap.improve
#check Aporilume.SeqPAV.Cap.conversionS
#check Aporilume.SeqPAV.Cap.conversionR
#check Aporilume.SeqPAV.Cap.theoremS
#check Aporilume.SeqPAV.Cap.theoremR
#check Aporilume.SeqPAV.Cap.separation
#check Aporilume.SeqPAV.Cap.length_cap
#check Aporilume.SeqPAV.Cap.nonattainment
#check Aporilume.SeqPAV.Cap.eventual

#print axioms Aporilume.SeqPAV.Election
#print axioms Aporilume.SeqPAV.Legal
#print axioms Aporilume.SeqPAV.hits
#print axioms Aporilume.SeqPAV.uniform
#print axioms Aporilume.SeqPAV.Cap.ratio
#print axioms Aporilume.SeqPAV.Cap.capped
#print axioms Aporilume.SeqPAV.Cap.Att
#print axioms Aporilume.SeqPAV.Cap.Cr
#print axioms Aporilume.SeqPAV.Cap.star
#print axioms Aporilume.SeqPAV.Cap.factor
#print axioms Aporilume.SeqPAV.Cap.count
#print axioms Aporilume.SeqPAV.Cap.unitScore
#print axioms Aporilume.SeqPAV.Cap.H
#print axioms Aporilume.SeqPAV.Cap.K
#print axioms Aporilume.SeqPAV.Cap.Pop
#print axioms Aporilume.SeqPAV.Cap.Bands
#print axioms Aporilume.SeqPAV.Cap.Bands.theta
#print axioms Aporilume.SeqPAV.Cap.Bands.loss
#print axioms Aporilume.SeqPAV.Cap.harmonic_le
#print axioms Aporilume.SeqPAV.Cap.K_atom
#print axioms Aporilume.SeqPAV.Cap.Pop.mass_K
#print axioms Aporilume.SeqPAV.Cap.Pop.cut
#print axioms Aporilume.SeqPAV.Cap.Bands.telescope
#print axioms Aporilume.SeqPAV.Cap.Bands.saving
#print axioms Aporilume.SeqPAV.Cap.Bands.removal
#print axioms Aporilume.SeqPAV.Cap.Bands.repaired
#print axioms Aporilume.SeqPAV.Cap.factor_bounds
#print axioms Aporilume.SeqPAV.Cap.cap_lt
#print axioms Aporilume.SeqPAV.Cap.eligible
#print axioms Aporilume.SeqPAV.Cap.att_bound
#print axioms Aporilume.SeqPAV.Cap.one_att
#print axioms Aporilume.SeqPAV.Cap.cap_mono
#print axioms Aporilume.SeqPAV.Cap.cap_le_star
#print axioms Aporilume.SeqPAV.Cap.cap_limit
#print axioms Aporilume.SeqPAV.Cap.from_conversion
#print axioms Aporilume.SeqPAV.Cap.project
#print axioms Aporilume.SeqPAV.Cap.transport
#print axioms Aporilume.SeqPAV.Cap.liftPop
#print axioms Aporilume.SeqPAV.Cap.copies
#print axioms Aporilume.SeqPAV.Cap.makeBands
#print axioms Aporilume.SeqPAV.Cap.marker
#print axioms Aporilume.SeqPAV.Cap.productPop
#print axioms Aporilume.SeqPAV.Cap.spread
#print axioms Aporilume.SeqPAV.Cap.improve
#print axioms Aporilume.SeqPAV.Cap.conversionS
#print axioms Aporilume.SeqPAV.Cap.conversionR
#print axioms Aporilume.SeqPAV.Cap.theoremS
#print axioms Aporilume.SeqPAV.Cap.theoremR
#print axioms Aporilume.SeqPAV.Cap.separation
#print axioms Aporilume.SeqPAV.Cap.length_cap
#print axioms Aporilume.SeqPAV.Cap.nonattainment
#print axioms Aporilume.SeqPAV.Cap.eventual
