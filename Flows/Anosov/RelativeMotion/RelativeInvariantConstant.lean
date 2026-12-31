module

public import Flows.Anosov.RelativeMotion.RelativeGlueOpen
public import Flows.Anosov.Visits.VisitsInvariant

/-! # Local invariance and ergodicity -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {g : M → ℝ}
    {U : Passage.Box A} {B : MeasuredBox μ U} {V : Volume M} {D : SignedDisk V B} {p : M}

/-- Invariant functions.
Apply ergodicity to measurable preimages. -/
theorem invariant_constant (he : Visits.Ergodic A μ) (hg : Measurable g)
    (h : ∀ t, ∀ᵐ q ∂μ, g (A.act t q) = g q) :
    ∃ a, g =ᵐ[μ] Function.const M a := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro s hs
  have hi (t) : ∀ᵐ q ∂μ, A.act t q ∈ g ⁻¹' s ↔ q ∈ g ⁻¹' s := by
    filter_upwards [h t] with q hq
    simp only [mem_preimage,hq]
  rcases he _ (hs.preimage hg).nullMeasurableSet hi with h₁|h₂
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h₁)
  exact Or.inl (ae_iff.mpr h₂)

/-- Invariance near a common point.
Transfer the short shift identity from a signed disk to its global representative. -/
theorem SignedDisk.local_invariant (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : p ∈ D.region) (he : ∀ᵐ q ∂μ, q ∈ D.region → g q = D.lift q) :
    ∀ᶠ z : ℝ × M in 𝓝 (0,p),
      ∃ U, IsOpen U ∧ z.2 ∈ U ∧ ∀ᵐ q ∂μ, q ∈ U → g (A.act z.1 q) = g q := by
  filter_upwards [(SignedDisk.near_shift h).eventually_nhds] with z hz
  have hc : ContinuousAt (fun q => (z.1,q)) z.2 := continuousAt_const.prodMk continuousAt_id
  obtain ⟨s,hs,ho,hs'⟩ := eventually_nhds_iff.mp (hc.eventually hz)
  refine ⟨s,ho,hs',?_⟩
  filter_upwards [he,(hp z.1).quasiMeasurePreserving.ae he] with q hq hq' hqs
  obtain ⟨hu,hw,hg⟩ := hs q hqs
  exact (hq' hw).trans (hg.trans (hq hu).symm)

end Flows.Anosov.Relative
