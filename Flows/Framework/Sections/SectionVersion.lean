module

public import Flows.Framework.Sections.SectionRatio

/-! # A version of the density on the supported section product -/

@[expose] public section
open Set Function Filter MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace Flows.Framework.SectionAgreement
variable {X Y : Type*} [MeasurableSpace Y] {m : Measure Y} {A L : ℝ}
open Product.Kept
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X}

/-- Positive open sets. Balls in the support are
preimages of balls in the original space. -/
theorem support_positive (ν : Measure X) :
    (ν.comap (Subtype.val : ν.support → X)).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU x hx
  have hh : 0 < ν (Metric.ball x.val r) :=
    (Measure.mem_support_iff_forall _).mp x.property _ (Metric.ball_mem_nhds _ hr)
  rw [← (inclusion ν).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet] at hh
  exact (hh.trans_le (measure_mono hs)).ne'

/-- The supported future is a Borel coordinate. A
closed subset of the original coordinate remains standard Borel. -/
theorem support_coordinate (h : BorelCoordinate X) (ν : Measure X) : BorelCoordinate ν.support := by
  let _ := h.standard
  let _ := (Measure.isClosed_support (μ := ν)).measurableSet.standardBorel
  let _ : MeasurableSpace (UniformSpace.Completion ν.support) := _root_.borel _
  let _ : BorelSpace (UniformSpace.Completion ν.support) := ⟨rfl⟩
  exact ⟨inferInstance,inferInstance,
    ((UniformSpace.Completion.continuous_coe ν.support).measurable.measurableEmbedding
      (UniformSpace.Completion.isUniformEmbedding_coe ν.support).injective).measurableSet_range,
    fun x z => h.2.2.2 x.val z.val⟩

/-- Supported density. The exceptional sets in the
four-point estimate and the normalization identities may depend on the
coordinates integrated earlier. -/
theorem supported_density [IsFiniteMeasure ν] [IsFiniteMeasure m] {H : X → Y → ℝ}
    (hν : ν univ = 1) (hl : 1 ≤ L) (ha : 0 ≤ A) (hm : Measurable (uncurry H))
    (hb : ∀ᵐ p ∂ν.prod m, H p.1 p.2 ∈ Icc L⁻¹ L)
    (hf : ∀ᵐ x ∂ν, (∫ y, H x y ∂m) = 1)
    (hg : ∀ᵐ y ∂m, (∫ x, H x y ∂ν) = 1)
    (he : ∀ᵐ y ∂m, ∀ᵐ p ∂ν.prod ν, ∀ᵐ v ∂m,
      |H p.1 y * H p.2 v / (H p.1 v * H p.2 y) - 1| ≤ A * dist p.1 p.2) :
    ∃ G : ν.support × Y → ℝ, Measurable G ∧
      (∀ᵐ p ∂(ν.comap (Subtype.val : ν.support → X)).prod m, H p.1 p.2 = G p) ∧
      (∀ p, G p ∈ Icc L⁻¹ L) ∧
      ∀ x z y, |G (x,y)-G (z,y)| ≤ A*L*dist x z := by
  let _ := support_positive ν
  have hi := inclusion ν
  have ht := hi.prod (MeasurePreserving.id m)
  have hu := hi.prod hi
  have hn : (ν.comap (Subtype.val : ν.support → X)) univ = 1 := by
    simpa using (hi.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans hν
  let H' := fun (x : ν.support) y => H x y
  have hs : ∀ᵐ y ∂m, Representative.Section (ν.comap (Subtype.val : ν.support → X))
      (A*L) 1 L (fun x => H' x y) := by
    refine ratio_sections hl ha (ht.quasiMeasurePreserving.ae hb)
      (hi.quasiMeasurePreserving.ae hf) ?_ ?_
    · filter_upwards [hg] with y hy
      exact (hi.integral_comp ((MeasurableEmbedding.subtype_coe
        Measure.isClosed_support.measurableSet)) (fun x => H x y)).trans hy
    · exact he.mono fun _ hy => hu.quasiMeasurePreserving.ae hy
  obtain ⟨G,hG,hg',hb',hd,_⟩ := Representative.density (H := H') hn hl
    (mul_nonneg ha (zero_le_one.trans hl)) one_pos (hm.comp ht.measurable) hs
    (hi.quasiMeasurePreserving.ae hf)
  exact ⟨uncurry G,hG,hg'.symm,fun p => hb' p.1 p.2,
    fun x z y => by simpa [Real.dist_eq] using hd y x z⟩

end Flows.Framework.SectionAgreement
