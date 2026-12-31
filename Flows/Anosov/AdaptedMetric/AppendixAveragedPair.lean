module

public import Flows.Anosov.AdaptedMetric.AppendixContract

/-! # Polarization of the averaged energy -/

@[expose] public section
open Manifold Bundle MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- The scalar product of the two transported vectors. -/
def paired (x : M) (v w : TangentSpace I₃ x) (t : ℝ) : ℝ :=
  let := A.metric
  ⟪A.push t x v, A.push t x w⟫

theorem paired_continuous (x : M) (v w : TangentSpace I₃ x) :
    Continuous (A.paired x v w) := by
  let := A.smooth
  let := A.metric
  obtain ⟨g,hg,hg'⟩ := A.regular.exists_contMDiff
  have : IsContinuousRiemannianBundle Space (fun x : M => TangentSpace I₃ x) :=
    ⟨g,hg.continuous,hg'⟩
  have h (u : TangentSpace I₃ x) :
      Continuous (fun t => (⟨A.act t x,A.push t x u⟩ : TangentBundle I₃ M)) :=
    A.tangent_action_continuous.comp (continuous_id.prodMk
      (continuous_const (y := (⟨x,u⟩ : TangentBundle I₃ M))))
  exact (h v).inner_bundle (h w)

/-- Integrate the pullback inner product in time. -/
def averagedPair (T : ℝ) (x : M) (v w : TangentSpace I₃ x) :=
  ∫ t in -T..T, A.paired x v w t

theorem averagedPair_self (T : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.averagedPair T x v v = A.averagedEnergy T x v := by
  let := A.metric
  simp only [averagedPair,paired,real_inner_self_eq_norm_sq,averagedEnergy,tangentEnergy,len]

theorem averagedPair_comm (T : ℝ) (x : M) (v w : TangentSpace I₃ x) :
    A.averagedPair T x v w = A.averagedPair T x w v := by
  let := A.metric
  simp only [averagedPair,paired,real_inner_comm (A.push _ x w)]

theorem averagedPair_add (T : ℝ) (x : M) (u v w : TangentSpace I₃ x) :
    A.averagedPair T x (u+v) w = A.averagedPair T x u w + A.averagedPair T x v w := by
  let := A.metric
  unfold averagedPair
  rw [← intervalIntegral.integral_add ((A.paired_continuous x u w).intervalIntegrable _ _)
    ((A.paired_continuous x v w).intervalIntegrable _ _)]
  simp only [paired,map_add,inner_add_left]

theorem averagedPair_mul (T : ℝ) (x : M) (a : ℝ) (v w : TangentSpace I₃ x) :
    A.averagedPair T x (a • v) w = a * A.averagedPair T x v w := by
  let := A.metric
  simp only [averagedPair,paired,map_smul,real_inner_smul_left,intervalIntegral.integral_const_mul]

/-- In a finite-dimensional tangent space the
bilinear form is continuous in both variables. -/
def averageForm (T : ℝ) (x : M) : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x →L[ℝ] ℝ := by
  let L := LinearMap.mk₂ ℝ (A.averagedPair T x) (A.averagedPair_add T x)
    (A.averagedPair_mul T x)
    (fun u v w => by rw [A.averagedPair_comm _ _ _ (v+w),A.averagedPair_add,
      A.averagedPair_comm _ _ v u,A.averagedPair_comm _ _ w u])
    (fun a u v => by rw [A.averagedPair_comm _ _ _ (a • v),A.averagedPair_mul,
      A.averagedPair_comm _ _ v u,smul_eq_mul])
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

theorem averageForm_apply (T : ℝ) (x : M) (v w : TangentSpace I₃ x) :
    A.averageForm T x v w = A.averagedPair T x v w := rfl

end Flows.Anosov.Flow
end
