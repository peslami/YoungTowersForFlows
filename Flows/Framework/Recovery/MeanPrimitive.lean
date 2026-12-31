module

public import Flows.Framework.Recovery.SobolevVersion

/-! # A primitive for the mean of Sobolev profiles -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
namespace SobolevLine

variable {D : Z → ℝ → ℝ}

/-- Interchanging a signed interval and the base.
The orientation of the interval is independent of the base point. -/
theorem interval_swap [IsFiniteMeasure μ] (hi : Integrable (uncurry D) (μ.prod volume))
    (b s : ℝ) :
    (∫ v in b..s, ∫ z, D z v ∂μ) = ∫ z, (∫ v in b..s, D z v) ∂μ := by
  have hj (u : Set ℝ) : Integrable (uncurry D) (μ.prod (volume.restrict u)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rcases le_total b s with h|h
  · simp only [intervalIntegral.integral_of_le h]
    exact (integral_integral_swap (hj _)).symm
  simp only [intervalIntegral.integral_of_ge h,integral_neg]
  rw [integral_integral_swap (hj _)]

/-- Mean as a primitive.
Select a height at which the original values are integrable and
agree almost everywhere on the base with the continuous values.
Compare with every other height having these two properties. -/
theorem mean_primitive [IsFiniteMeasure μ] (hm : Measurable (uncurry F))
    (hi : Integrable (uncurry F) (μ.prod volume)) (h : ∀ z, SobolevLine (F z))
    (hd : Integrable (uncurry D) (μ.prod volume))
    (he : ∀ z, D z =ᵐ[volume] deriv (h z).value) :
    ∃ b c : ℝ, (fun s => ∫ z, F z s ∂μ) =ᵐ[volume]
      fun s => c + ∫ v in b..s, ∫ z, D z v ∂μ := by
  have ht : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ z ∂μ, F z s = (h z).value s := by
    apply (Measure.ae_ae_comm (p := fun z s => F z s = (h z).value s)
      (measurableSet_eq_fun hm (measurable_value hm h))).mp
    exact Eventually.of_forall fun z => (h z).agrees
  obtain ⟨b,hb,hb'⟩ := (ht.and hi.prod_left_ae).exists
  refine ⟨b,∫ z, F z b ∂μ,?_⟩
  filter_upwards [ht,hi.prod_left_ae] with s hs hs'
  change Integrable (fun z => F z b) μ at hb'
  change Integrable (fun z => F z s) μ at hs'
  rw [interval_swap hd,← sub_eq_iff_eq_add',← integral_sub hs' hb']
  apply integral_congr_ae
  filter_upwards [hb,hs] with z hz hz'
  rw [hz,hz',intervalIntegral.integral_congr_ae ((he z).mono fun _ hv _ => hv),
    ((h z).local_ac b s).integral_deriv_eq_sub]

/-- Local absolute continuity of a primitive.
Change the lower endpoint to an endpoint of the interval under consideration. -/
theorem primitive_ac (hi : Integrable g) (b c u v : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => c + ∫ x in b..s, g x) u v := by
  have he : (fun s => c + ∫ x in b..s, g x) =
      (fun _ => c + ∫ x in b..u, g x) + (fun s => ∫ x in u..s, g x) := by
    funext s
    rw [Pi.add_apply,add_assoc,intervalIntegral.integral_add_adjacent_intervals
      hi.intervalIntegrable hi.intervalIntegrable]
  rw [he]
  exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
    (hi.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

end SobolevLine
end
end Flows.Framework
