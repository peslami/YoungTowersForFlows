module

public import Flows.Framework.ReturnMaps.SignedSegments

/-! # Integrals after changing the origin

The correction is an integrable difference of endpoint terms, whose
integral vanishes under the invariant return measure. The same argument
applies to the mean return time.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {X Y M ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    {ψ : BorelFlow M}
variable {D : RectangleReturn ψ X Y ι}
variable {m : Measure (X × Y)} {g : M → ℝ} {L : ℝ}

/-- Cancellation under a return. The endpoint
correction has integral zero. -/
theorem integral_correction {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {R : P → P} (hR : MeasurePreserving R μ μ) {f k : P → ℝ}
    (hf : Integrable f μ) (hk : Integrable k μ) :
    (∫ p, f p + k (R p) - k p ∂μ) = ∫ p, f p ∂μ := by
  have hi : Integrable (fun p => k (R p)) μ := hR.integrable_comp_of_integrable hk
  have he := integral_map hR.measurable.aemeasurable
    (f := k) (by rw [hR.map_eq]; exact hk.aestronglyMeasurable)
  rw [hR.map_eq] at he
  have hs : Integrable (fun p => f p + k (R p)) μ := hf.add hi
  rw [integral_sub hs hk,integral_add hf hi,← he,add_sub_cancel_right]

namespace Alignment
variable (H : Alignment D)

/-- Single segment correction. Compare the two
decompositions at the original and shifted endpoints. -/
theorem correction (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (i : ι) (x : X) (hx : x ∈ D.strip i) (y : Y) :
    ψ.segment g (H.stable (x,y)) (H.timeS x) =
      ψ.segment g (D.point (x,y)) (D.t (x,y)) +
      ψ.segment g (D.point (D.R (x,y))) (H.A (D.R (x,y))) -
      ψ.segment g (D.point (x,y)) (H.A (x,y)) := by
  have he : H.A (x,y) + H.timeS x = D.t (x,y) + H.A (D.R (x,y)) := by
    rw [(H.formulas i x hx y).1,RectangleReturn.adjusted,add_sub_cancel]
  have hw := congrArg (ψ.segment g (D.point (x,y))) he
  rw [ψ.segment_add hg hb,ψ.segment_add hg hb,D.returns i x hx y] at hw
  unfold stable
  linarith only [hw]

variable [IsFiniteMeasure m]

/-- Integral over stable origins. Bounded alignment
and integrable return time suffice for cancellation even when some
shifted return times are negative. -/
theorem stable_integral (hR : MeasurePreserving D.R m m)
    (hs : ∀ᵐ p ∂m, ∃ i, p.1 ∈ D.strip i) (ht : Integrable D.t m)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, ψ.segment g (H.stable p) (H.timeS p.1) ∂m) =
      ∫ p, ψ.segment g (D.point p) (D.t p) ∂m := by
  have ha : Integrable H.A m := Integrable.of_bound
    H.measurable_offsets.1.aestronglyMeasurable H.K
    (Filter.Eventually.of_forall fun p => (H.bounds p).1)
  refine Eq.trans (integral_congr_ae ?_) (integral_correction hR
    (ψ.integrable_segment hg hb D.point_measurable ht)
    (ψ.integrable_segment hg hb D.point_measurable ha))
  filter_upwards [hs] with p hp
  obtain ⟨i,hi⟩ := hp
  exact H.correction hg hb i p.1 hi p.2

/-- Mean stable time. Evaluate the signed formula
on the constant observable one. -/
theorem stable_mean (hR : MeasurePreserving D.R m m)
    (hs : ∀ᵐ p ∂m, ∃ i, p.1 ∈ D.strip i) (ht : Integrable D.t m) :
    (∫ p, H.timeS p.1 ∂m) = ∫ p, D.t p ∂m := by
  simpa [BorelFlow.segment] using H.stable_integral hR hs ht
    (measurable_const (a := (1 : ℝ))) (L := 1) (fun _ => by simp)

end Alignment
end Flows.Framework
