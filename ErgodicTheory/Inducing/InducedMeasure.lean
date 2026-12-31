module

public import ErgodicTheory.Inducing.Kac

/-! # Invariance under the first-return map

Apply the return-sum identity to a test function and its translate.
Their sums differ only at the two endpoints. This proves invariance
before normalizing the measure of the rectangle.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.Inducing
variable {S : Type*} {f : S → S} {R B : Set S} {n : S → ℕ}
open Tower

/-- Induced map. Use the measurable return index
also at points outside the rectangle, which have zero restricted mass. -/
def induced (f : S → S) (n : S → ℕ) (x : S) := f^[n x] x

/-- Endpoint difference. Shift the entire finite sum
by one iterate. -/
theorem endpoints (f : S → S) (g : S → ℝ) (j : ℕ) (x : S) :
    g (f^[j] x) = elapsed f (g ∘ f) j x - elapsed f g j x + g x := by
  induction j generalizing x with
  | zero => simp [elapsed]
  | succ j ih =>
    rw [iterate_succ_apply,elapsed,elapsed,ih,comp_apply]
    ring

variable [MeasurableSpace S] {μ : Measure S}

namespace FirstReturn
variable (h : FirstReturn f R n μ)
include h

/-- Measurable return. Separate the possible return
indices before applying the corresponding iterate. -/
theorem measurable : Measurable (induced f n) := by
  have he : Measurable fun p : ℕ × S => f^[p.1] p.2 :=
    measurable_from_prod_countable_right fun j => h.preserves.measurable.iterate j
  exact he.comp (h.index.prodMk measurable_id)

variable [IsFiniteMeasure μ]

/-- Integral invariance on the rectangle. The original
measure is invariant, so the integrals of the two return sums agree. -/
theorem integral_induced {g : S → ℝ} (hg : Measurable g) (hi : Integrable g μ) :
    (∫ x in R, g (induced f n x) ∂μ) = ∫ x in R, g x ∂μ := by
  have hm := hg.comp h.preserves.measurable
  have hj := h.preserves.integrable_comp_of_integrable hi
  have hw := h.integrable hm hj
  have hu := h.integrable hg hi
  have he : (∫ x, (g ∘ f) x ∂μ) = ∫ x, g x ∂μ := by
    have hh := integral_map (μ := μ) h.preserves.measurable.aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [h.preserves.map_eq] at hh
    exact hh.symm
  calc
    _ = ∫ x in R, (elapsed f (g ∘ f) (n x) x - elapsed f g (n x) x) + g x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => endpoints f g (n x) x)
    _ = _ := by
      have hd : Integrable (fun x => elapsed f (g ∘ f) (n x) x - elapsed f g (n x) x)
          (μ.restrict R) := hw.sub hu
      rw [integral_add hd hi.restrict,integral_sub hw hu,h.kac hm hj,h.kac hg hi,he,
        sub_self,zero_add]

/-- Induced invariance. Test the integral identity on
indicators, using finiteness to recover the masses. -/
theorem invariant : MeasurePreserving (induced f n) (μ.restrict R) (μ.restrict R) := by
  refine ⟨h.measurable,Measure.ext fun B hb => ?_⟩
  have hm : Measurable (B.indicator (1 : S → ℝ)) := measurable_const.indicator hb
  have he := h.integral_induced hm ((integrable_const (1 : ℝ)).indicator hb)
  have hw : (fun x => B.indicator (1 : S → ℝ) (induced f n x)) =
      (induced f n ⁻¹' B).indicator 1 := by
    funext x
    by_cases hx : induced f n x ∈ B <;> simp [indicator,hx]
  rw [hw,integral_indicator_one (h.measurable hb),integral_indicator_one hb,
    Measure.real_def,Measure.real_def] at he
  rw [Measure.map_apply h.measurable hb]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end FirstReturn
end Flows.Framework.Inducing
