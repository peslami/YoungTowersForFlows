module

public import Flows.Anosov.RelativeMotion.RelativeBoxVolume
public import Flows.Anosov.Visits.RelativeJacContinuous

/-! # Thickening a horizontal interval -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {y r d : ℝ}

/-- Stable interval.
Select a one-sided interval of fixed length. -/
theorem stable_interval (hd : 0 < d) (hr : d < r) (hy : y ∈ ball (0:ℝ) r) :
    ∃ J : Set ℝ, OrdConnected J ∧ MeasurableSet J ∧ y ∈ J ∧
      J ⊆ ball (0:ℝ) r ∧ J ⊆ ball y (2*d) ∧ volume J = ENNReal.ofReal d := by
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at hy
  rcases le_total y 0 with h|h
  · refine ⟨Icc y (y+d),ordConnected_Icc,measurableSet_Icc,
      left_mem_Icc.mpr (by linarith),?_,?_,?_⟩
    · intro z hz
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      constructor <;> linarith [hz.1,hz.2]
    · intro z hz
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hz.1,hz.2]
    rw [Real.volume_Icc,add_sub_cancel_left]
  refine ⟨Icc (y-d) y,ordConnected_Icc,measurableSet_Icc,
    right_mem_Icc.mpr (by linarith),?_,?_,?_⟩
  · intro z hz
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  · intro z hz
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  rw [Real.volume_Icc,sub_sub_cancel]

/-- Integration over a product.
Integrate out the time and stable coordinates. -/
theorem thickening {I J K : Set ℝ} {f : ℝ → ℝ≥0∞}
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hk : MeasurableSet K)
    (hf : ContinuousOn f I) :
    (∫⁻ z in ((I ×ˢ J) ×ˢ K), f z.1.1) = volume K * volume J * ∫⁻ x in I, f x := by
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => f z.1) (I ×ˢ J) :=
    hf.comp continuous_fst.continuousOn fun _ hz => hz.1
  have h₂ : ContinuousOn (fun z : Coordinates => f z.1.1) ((I ×ˢ J) ×ˢ K) :=
    h₁.comp continuous_fst.continuousOn fun _ hz => hz.1
  change (∫⁻ z in ((I ×ˢ J) ×ˢ K), f z.1.1 ∂((volume.prod volume).prod volume)) = _
  rw [setLIntegral_prod_symm _ (h₂.aemeasurable ((hi.prod hj).prod hk))]
  simp_rw [setLIntegral_prod_symm _ (h₁.aemeasurable (hi.prod hj)),
    setLIntegral_const]
  ring

end Flows.Anosov.Relative
