module

public import Flows.Framework.ReturnMaps.RectangleMeasure

/-! # Integration in a suspension over the original section

The original roof is nonnegative and integrable. The later adjustment
of origins can introduce negative terminal times, so the fiber integral
is expressed as a signed segment.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.SectionMap
open Tower
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {ψ : BorelFlow M}
    (P : SectionMap ψ S) {μ : Measure S} {g : M → ℝ} {L : ℝ}

/-- Section projection. Start at the embedded
point on the original section and flow for the given real time. -/
def project (z : S × ℝ) : M := ψ.act z.2 (P.embed z.1)

/-- Suspension measure in phase space. Project
the measure under the original roof. -/
noncomputable def phase (μ : Measure S) : Measure M :=
  (lift μ P.τ).map P.project

/-- Measurable section projection. The time and the
initial point vary jointly. -/
theorem project_measurable : Measurable P.project :=
  ψ.measurable.comp (measurable_snd.prodMk (P.embedding.comp measurable_fst))

/-- Finite measure under the roof. Integrability gives
the finiteness required before normalization. -/
theorem finite_region_of_roof {r : S → ℝ} (hr : Measurable r) (hi : Integrable r μ) :
    IsFiniteMeasure ((μ.prod volume).restrict (region r)) := by
  constructor
  rw [Measure.restrict_apply_univ,Measure.prod_apply (measurable_region hr)]
  have he (x : S) : Prod.mk x ⁻¹' region r = Ico 0 (r x) := rfl
  simp_rw [he,Real.volume_Ico,sub_zero]
  exact hi.lintegral_lt_top

/-- Original suspension integral. Endpoints of a
time interval have zero Lebesgue measure. -/
theorem projected_integral {r : S → ℝ} {b : S → M} (hrf : Measurable r)
    (hb₀ : Measurable b) [IsFiniteMeasure μ] (hi : Integrable r μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ r x) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂(lift μ r).map (fun z => ψ.act z.2 (b z.1))) =
      (∫ x, r x ∂μ)⁻¹ * ∫ x, ψ.segment g (b x) (r x) ∂μ := by
  let _ := finite_region_of_roof hrf hi
  have hproj : Measurable (fun z : S × ℝ => ψ.act z.2 (b z.1)) :=
    ψ.measurable.comp (measurable_snd.prodMk (hb₀.comp measurable_fst))
  let u := g ∘ (fun z : S × ℝ => ψ.act z.2 (b z.1))
  have hu : IntegrableOn u (region r) (μ.prod volume) :=
    Integrable.of_bound (hg.comp hproj).aestronglyMeasurable L
      (Eventually.of_forall fun _ => hb _)
  have hr := measurable_region hrf
  rw [integral_map hproj.aemeasurable hg.aestronglyMeasurable,
    lift,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    integral_eq_lintegral_of_nonneg_ae hp hrf.aestronglyMeasurable]
  congr 1
  change (∫ z in region r, u z ∂μ.prod volume) = _
  rw [← integral_indicator hr,integral_prod _ ((integrable_indicator_iff hr).mpr hu)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  change (∫ s, (Ico 0 (r x)).indicator (fun t => g (ψ.act t (b x))) s) = _
  rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
    BorelFlow.segment,intervalIntegral.integral_of_le hx]

/-- Finite measure under the roof. Integrability gives
the finiteness required before normalization. -/
theorem finite_region (hi : Integrable P.τ μ) :
    IsFiniteMeasure ((μ.prod volume).restrict (region P.τ)) := by
  exact finite_region_of_roof P.roof_measurable hi

/-- Original suspension integral. Endpoints of a
time interval have zero Lebesgue measure. -/
theorem phase_integral [IsFiniteMeasure μ] (hi : Integrable P.τ μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ P.τ x) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂P.phase μ) =
      (∫ x, P.τ x ∂μ)⁻¹ * ∫ x, ψ.segment g (P.embed x) (P.τ x) ∂μ := by
  exact projected_integral P.roof_measurable P.embedding hi hp hg hb

/-- Integral along a finite section orbit. Each
summand starts at its own section point and uses its own roof. -/
theorem segment_sum (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) (j : ℕ) (x : S) :
    ψ.segment g (P.embed x) (elapsed P.f P.τ j x) =
      elapsed P.f (fun y => ψ.segment g (P.embed y) (P.τ y)) j x := by
  induction j generalizing x with
  | zero => simp [elapsed,BorelFlow.segment]
  | succ j ih =>
    rw [elapsed,ψ.segment_add hg hb,P.step,ih]
    rfl

end Flows.Framework.SectionMap
