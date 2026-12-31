module

public import Flows.Framework.Suspension.ArrivalSets

/-! # The Gibbs identity from rectangle invariance

Transport the strip integral through the rectangle return, then
integrate the density in the past coordinate with the future fixed.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D

/-- Transport of a strip integral. A Borel arrival
set recognizing the strip permits a direct change of variables. -/
theorem transport [Countable ι] (i : ι) {W : Set Y} (hw : MeasurableSet W)
    (ha : ∀ᵐ p ∂m, (R p).2 ∈ W ↔ p.1 ∈ A i)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in A i, f x ∂μ) =
      ∫⁻ p, (Prod.snd ⁻¹' W).indicator (fun z => f (B.inverse i z.1)) p ∂m := by
  have he (g : X → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g x ∂μ) = ∫⁻ p, g p.1 ∂m := by
    rw [← lintegral_map hg measurable_fst,D.fst.map_eq]
  have hu (g : X × Y → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, g p ∂m) = ∫⁻ p, g (R p) ∂m := by
    rw [← lintegral_map hg D.invariant.measurable,D.invariant.map_eq]
  rw [← lintegral_indicator (D.sets i),he _ (hf.indicator (D.sets i)),
    hu ((Prod.snd ⁻¹' W).indicator (fun z => f (B.inverse i z.1))) ((hf.comp ((D.inverse i).comp measurable_fst)).indicator (measurable_snd hw))]
  apply lintegral_congr_ae
  filter_upwards [ha,D.factor] with p hp h
  by_cases hx : p.1 ∈ A i
  · rw [indicator_of_mem hx,indicator_of_mem (show R p ∈ Prod.snd ⁻¹' W from hp.mpr hx),
      h,D.left i _ hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem
      (show R p ∉ Prod.snd ⁻¹' W from mt hp.mp hx)]

/-- Branch weight. Integrate over the entire
past image with the future coordinate fixed. -/
noncomputable def weight (B : BranchData X Y ι) (ν : Measure Y)
    (H : X × Y → ℝ) (i : ι) (x : X) : ℝ :=
  ∫ y in range (B.stable i), H (x,y) ∂ν

variable [IsFiniteMeasure ν] {C : ℝ}

/-- Fiber integrability. A uniform density bound
works on every restricted past measure. -/
theorem fiber (hu : ∀ p, H p ≤ C) (x : X) (W : Set Y) :
    Integrable (fun y => H (x,y)) (ν.restrict W) :=
  Integrable.of_bound (D.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    C (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_pos (D.positive _)]
      exact hu _)

/-- Integration in the past coordinate. The equality
of restricted measures allows use of a Borel representative. -/
theorem integrate_past (hu : ∀ p, H p ≤ C) (i : ι) {W : Set Y} (hw : MeasurableSet W)
    (ha : W =ᵐ[ν] range (B.stable i)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, (Prod.snd ⁻¹' W).indicator (fun z => g z.1) p ∂m) =
      ∫⁻ x, ENNReal.ofReal (weight B ν H i x) * g x ∂μ := by
  have hm : Measurable ((Prod.snd ⁻¹' W).indicator (fun z : X × Y => g z.1)) :=
    (hg.comp (measurable_fst (β := Y))).indicator (measurable_snd hw)
  rw [D.density,lintegral_withDensity_eq_lintegral_mul _ D.measurable.ennreal_ofReal hm,
    lintegral_prod _ (D.measurable.ennreal_ofReal.mul hm).aemeasurable]
  apply lintegral_congr
  intro x
  have hn : Measurable (fun y => ENNReal.ofReal (H (x,y))) :=
    (D.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [weight,← Measure.restrict_congr_set ha,ofReal_integral_eq_lintegral_ofReal
    (D.fiber hu x W) (Eventually.of_forall fun y => (D.positive _).le),
    ← lintegral_indicator hw,← lintegral_mul_const _ (hn.indicator hw)]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ W <;> simp [indicator,h]

variable [Countable ι] [StandardBorelSpace Y]

/-- Gibbs integral. The density formula holds for
every nonnegative measurable test, including infinite values. -/
theorem change (hu : ∀ p, H p ≤ C) (i : ι) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in A i, f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (weight B ν H i x) * f (B.inverse i x) ∂μ := by
  obtain ⟨W,hw,ha,hr⟩ := D.arrivals
  exact (D.transport i (hw i) (hr i) hf).trans
    (D.integrate_past hu i (hw i) (ha i) (hf.comp (D.inverse i)))

end Flows.Framework.RectangleLaw
