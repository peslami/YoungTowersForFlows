module

public import ErgodicTheory.Observables.Profiles
public import Flows.Framework.Towers.YoungStructure

/-! # Uniform height integrability -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}

/-- Height integral. Integrating the elementary
quadratic bound on the supporting interval gives an estimate
linear in the height norm bound. -/
theorem HeightBound.integral {u : ℝ → ℝ} (h : HeightBound u K)
    (hu : Measurable u) (hk : 0 < K) (hr : 1 ≤ R)
    (hs : ∀ s, R ≤ |s| → u s = 0) :
    Integrable u ∧ (∫ s, |u s|) ≤ (1 + 2*R)*K := by
  let I := Icc (-R) R
  let v : ℝ → ℝ := I.indicator 1
  have hv : Integrable v := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp [Real.volume_Icc]))
  have hi : (∫ s, v s) = 2*R := by
    rw [show v = I.indicator 1 from rfl,integral_indicator_one measurableSet_Icc,
      Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  let w := fun s => u s ^ 2 / K + v s * K
  have hw : Integrable w := (h.2.1.div_const K).add (hv.mul_const K)
  have hm (s) : |u s| ≤ w s := by
    by_cases he : s ∈ I
    · simp only [w,v,indicator_of_mem he,Pi.one_apply,one_mul]
      rw [← sub_le_iff_le_add,le_div_iff₀ hk]
      nlinarith [sq_nonneg (|u s| - K),sq_abs (u s),mul_nonneg (abs_nonneg (u s)) hk.le]
    · have hR : R ≤ |s| := le_of_not_gt (fun hlt => he (abs_le.mp hlt.le))
      simp [w,v,he,hs s hR]
  have ha : Integrable u := hw.mono' hu.aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hm s)
  refine ⟨ha,(integral_mono ha.abs hw hm).trans ?_⟩
  unfold w
  rw [integral_add (h.2.1.div_const K) (hv.mul_const K),integral_div,
    integral_mul_const,hi,add_mul,one_mul]
  exact add_le_add_left ((div_le_iff₀ hk).mpr (by simpa [sq] using h.2.2)) _

end Flows.Framework
