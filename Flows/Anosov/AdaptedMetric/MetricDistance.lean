module

public import Flows.Anosov.AdaptedMetric.MetricComparison

/-! # Comparison of the two length distances -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
local notation "TM" => (fun x : M => TangentSpace I₃ x)

/-- The ambient extended distance defined by the
chosen fiber metric. The family of admissible curves is unchanged. -/
def distanceIn (g : RiemannianBundle TM) (x y : M) :=
  letI := g
  riemannianEDist I₃ x y

/-- An upper bound on the ratio of lengths holds with
the same constant after taking the infimum over connecting curves. -/
theorem distanceIn_le {g h : RiemannianBundle TM} {C : ℝ} (hC : 0 < C)
    (H : ∀ x, ∀ v : TangentSpace I₃ x, lengthIn g x v ≤ C * lengthIn h x v)
    (x y : M) : distanceIn g x y ≤ ENNReal.ofReal C * distanceIn h x y := by
  have hn := (ENNReal.ofReal_pos.mpr hC).ne'
  simp only [distanceIn,riemannianEDist_def,ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine iInf_mono fun γ => iInf_mono fun hγ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  let v := (mfderiv (𝓡∂ 1) I₃ γ t) 1
  have he (k : RiemannianBundle TM) :
      ENNReal.ofReal (lengthIn k (γ t) v) = (letI := k; ‖v‖ₑ) := by
    let := k
    exact ofReal_norm v
  have hv := ENNReal.ofReal_le_ofReal (H (γ t) v)
  rw [ENNReal.ofReal_mul hC.le,he g,he h] at hv
  exact hv

/-- The extended distance from the new metric
is finite and comparable in both directions to the original distance. -/
theorem comparable (A : Flow M) (g : RiemannianBundle TM)
    (hg : letI := A.smooth; letI := g; IsContinuousRiemannianBundle Space TM) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M, distanceIn g x y ≠ ∞ ∧
      (distanceIn g x y).toReal ≤ C * dist x y ∧
      dist x y ≤ C * (distanceIn g x y).toReal := by
  let := A.smooth
  let := A.compact
  let := A.metric
  obtain ⟨k,hk,he⟩ := A.regular.exists_contMDiff
  have hm : IsContinuousRiemannianBundle Space TM := ⟨k,hk.continuous,he⟩
  obtain ⟨C,hC,h⟩ := lengthIn_le g A.metric hg hm
  obtain ⟨D,hD,h'⟩ := lengthIn_le A.metric g hm hg
  refine ⟨max C D,hC.trans (le_max_left _ _),fun x y => ?_⟩
  have hd : distanceIn A.metric x y = edist x y := (A.distance.out x y).symm
  have hu := distanceIn_le (zero_lt_one.trans_le hC) h x y
  have hl := distanceIn_le (zero_lt_one.trans_le hD) h' x y
  rw [hd] at hu hl
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (edist_ne_top x y)) hu
  have hu' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (edist_ne_top x y)) hu
  have hl' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans hC),← dist_edist] at hu'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans hD),← dist_edist] at hl'
  exact ⟨hn,hu'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
    hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩

end Flows.Anosov.Equilibrium
end
