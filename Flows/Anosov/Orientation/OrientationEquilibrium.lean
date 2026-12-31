module

public import Flows.Anosov.Equilibrium.Variational

/-! # Variational principle on a double cover -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Double
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N]
    {A : Flow M} {B : Flow N} {p : Double M N}
    {μ : Measure M} {ν : Measure N} {φ : M → ℝ}

omit [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N] in
/-- Lifting the Hölder bounds.
A nonexpanding projection preserves both bounds for any positive exponent. -/
theorem Short.holder (hp : p.Short) {E : Type*} [NormedAddCommGroup E]
    {f : M → E} {α K : ℝ} (ha : 0 < α) (hf : HolderControl f α K) :
    HolderControl (f ∘ p.proj) α K :=
  ⟨hf.nonneg,fun _ => hf.bound _,fun x y => (hf.variation _ _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hp x y) ha.le) hf.nonneg)⟩

/-- Projected invariant measure.
Project an arbitrary competitor from the cover. -/
theorem Lifts.project (h : p.Lifts A B) (hv : B.Invariant ν) :
    A.Invariant (ν.map p.proj) :=
  ⟨by rw [Measure.map_apply p.cont.measurable MeasurableSet.univ,preimage_univ,hv.1],
    fun t => h.projected ⟨p.cont.measurable,rfl⟩ (hv.2 t)⟩

/-- Lifted invariant measure.
The symmetric lift supplies a competitor above every base measure. -/
theorem Lifts.invariant (h : p.Lifts A B) (s : p.Section) (hm : A.Invariant μ) :
    B.Invariant (s.lift μ) :=
  ⟨s.unit μ hm.1,fun t => s.invariant μ h (hm.2 t)⟩

/-- Equality of the variational functionals.
Use entropy equality and the integral formula for a pushforward. -/
theorem Lifts.energy (h : p.Lifts A B) (hp : MeasurePreserving p.proj ν μ)
    (hv : B.Invariant ν) (hf : Measurable φ) :
    B.energy (φ ∘ p.proj) ν = A.energy φ μ := by
  have he : (∫ x, φ (p.proj x) ∂ν) = ∫ x, φ x ∂μ := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  unfold Flow.energy
  rw [h.entropy hp hv.1 (hv.2 1)]
  simp only [Function.comp_apply,he]

/-- Equality of pressure.
Compare the two suprema by projection and by the equal-weight lift. -/
theorem Lifts.pressure (h : p.Lifts A B) (hf : Measurable φ) :
    B.pressure (φ ∘ p.proj) = A.pressure φ := by
  let := A.compact
  let := B.compact
  obtain ⟨s⟩ := p.has_section
  unfold Flow.pressure
  apply le_antisymm
  · refine iSup₂_le fun ν hv => ?_
    rw [h.energy (μ := ν.map p.proj) ⟨p.cont.measurable,rfl⟩ hv hf]
    exact le_iSup₂_of_le _ (h.project hv) le_rfl
  refine iSup₂_le fun μ hm => ?_
  rw [← h.energy (s.push μ) (h.invariant s hm) hf]
  exact le_iSup₂_of_le _ (h.invariant s hm) le_rfl

/-- Equilibrium on the cover.
Project each competitor and apply the variational inequality downstairs. -/
theorem Lifts.equilibrium (h : p.Lifts A B) (hp : p.Short) (s : p.Section)
    (he : A.Equilibrium φ μ) : B.Equilibrium (φ ∘ p.proj) (s.lift μ) := by
  obtain ⟨α,K,ha,hb,hf⟩ := he.1
  have hm := (hf.continuous ha).measurable
  refine ⟨⟨α,K,ha,hb,hp.holder ha hf⟩,h.invariant s he.2.1,fun ν hv => ?_⟩
  rw [h.energy (μ := ν.map p.proj) ⟨p.cont.measurable,rfl⟩ hv hm,
    h.energy (s.push μ) (h.invariant s he.2.1) hm]
  exact he.2.2 _ (h.project hv)

end Flows.Anosov.Double
