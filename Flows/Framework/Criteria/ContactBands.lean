module

public import Flows.Framework.Criteria.ContactWitness

/-! # Uniform conditions for distance boxes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}


/-- Local hypotheses at all small scales.
The anchor measures may vary with both scales and with
the box. The constants are fixed before these choices. -/
structure Scales (s : X → Y → ℝ) (ν : Measure X) (m : Measure Y)
    (d : X → X → Y → ℝ) (C c α β : ℝ) : Prop where
  upper : 1 ≤ C
  lower : 0 < c
  decay : 0 < α
  width : 0 < β ∧ β < 1/4
  measurable : Measurable fun q : X × X × Y => d q.1 q.2.1 q.2.2
  nonneg : ∀ x z y, 0 ≤ d x z y
  diagonal : ∀ z y, d z z y = 0
  bands : SmallDyadic fun r => ∃ b S, Layout s ν m d C α β r b S ∧
    ∀ ρ : ℝ, (∃ n : ℕ, ρ = (1/2 : ℝ)^n) →
      ρ ∈ Icc (r ^ (1+β)) (r ^ (1-β)) → ∀ P ∈ S, ∃ σ, Endpoints s ν m d C c b ρ P σ

/-- Conditions for a sufficiently contracting branch system.
Use the whole future and unit densities throughout.
The factor in the coherence bounds is one half. -/
theorem Scales.conditions [IsFiniteMeasure m] (h : Scales B.shift ν m d C c α β)
    (F : X → X) (hν : ν univ = 1) (hs : Measurable (uncurry B.shift))
    {t : ℝ} (ht : 2*t*C ≤ 1) (ht' : 0 ≤ t)
    (hc : ∀ i x z y, d (B.inverse i x) (B.inverse i z) y ≤ t*d x z (B.stable i y)) :
    Conditions B F ν m univ (Visits.fullFamily F hν) (2*C) c 1 (1/2) β α := by
  have hC := h.upper
  refine ⟨MeasurableSet.univ,by simp [hν],by positivity,h.lower,one_pos,by norm_num,
    h.width,h.decay,?_⟩
  obtain ⟨δ,hδ,hh⟩ := h.bands
  refine ⟨min δ 1,by positivity,fun r hr hu hr' => ?_⟩
  obtain ⟨b,S,hb,he⟩ := hh r hr (lt_min_iff.mp hu).1 hr'
  have ha := hb.pair hC hr h.nonneg ht ht' hc
  refine ⟨data S d b β r,hb.geometry h.measurable hC hr F hν,
    ae_of_all _ fun x => ae_of_all _ (ha x),fun ρ hρ hl P hP => ?_⟩
  obtain ⟨σ,hw⟩ := he ρ hρ hl P hP
  exact ⟨_,hw.witness (hb.measurable P hP).1 (hb.measurable P hP).2 (hb.mass P hP).2
    h.measurable h.diagonal hs F hν hC hr (lt_min_iff.mp hu).2.le h.width.1 hl.1 ha⟩

end
end Flows.Framework.Contact
