module

public import Flows.Anosov.AdaptedMetric.AppendixAveragedPair

/-! # The topology of the averaged inner product -/

@[expose] public section
open Manifold Bundle Metric Bornology
noncomputable section
namespace Flows.Anosov.Equilibrium

/-- A positive definite continuous bilinear form in
finite dimension has bounded open unit ball. -/
theorem bounded_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : E →L[ℝ] E →L[ℝ] ℝ) (h : ∀ v, v ≠ 0 → 0 < f v v) :
    IsVonNBounded ℝ {v | f v v < 1} := by
  have hc : Continuous fun v => f v v := f.continuous.clm_apply continuous_id
  have hp (v : E) (hv : v ∈ sphere (0:E) 1) : 0 < f v v :=
    h v (by intro he; simp [he] at hv)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E) 1).bddAbove_image
    (hc.continuousOn.inv₀ fun v hv => (hp v hv).ne')
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨max 1 C,fun v hv => ?_⟩
  by_cases hn : ‖v‖ ≤ 1
  · exact hn.trans (le_max_left _ _)
  have hv' : 0 < ‖v‖ := by linarith
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0:E) 1 := by
    simp [u,norm_smul,inv_mul_cancel₀ hv'.ne']
  have h₁ : ‖v‖^2 * f u u < 1 := by
    change f v v < 1 at hv
    rw [show v = ‖v‖ • u from (smul_inv_smul₀ hv'.ne' v).symm] at hv
    simpa [sq,mul_assoc] using hv
  refine le_trans ?_ ((hC (Set.mem_image_of_mem _ hu)).trans (le_max_right _ _))
  change ‖v‖ ≤ (f u u)⁻¹
  rw [← one_div,le_div_iff₀ (hp u hu)]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : ‖v‖ ≤ ‖v‖^2) (hp u hu).le).trans h₁.le

end Flows.Anosov.Equilibrium

namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

theorem form_positive {T : ℝ} (hT : 0 < T) (x : M) (v : TangentSpace I₃ x) (hv : v ≠ 0) :
    0 < A.averageForm T x v v := by
  rw [averageForm_apply,averagedPair_self]
  exact A.average_positive hT hv

theorem form_bounded {T : ℝ} (hT : 0 < T) (x : M) :
    IsVonNBounded ℝ {v | A.averageForm T x v v < 1} := by
  let := A.metric
  let := FiniteDimensional.proper ℝ (TangentSpace I₃ x)
  exact Flows.Anosov.Equilibrium.bounded_ball _ (A.form_positive hT x)

/-- Polarization recovers the averaged form from the
jointly continuous energy. -/
theorem averageForm_polarize (T : ℝ) (x : M) (v w : TangentSpace I₃ x) :
    A.averageForm T x v w =
      (A.averagedEnergy T x (v+w) - A.averagedEnergy T x v - A.averagedEnergy T x w) / 2 := by
  simp only [← A.averagedPair_self, ← A.averageForm_apply,map_add,
    add_apply]
  rw [A.averageForm_apply _ _ w v,A.averagedPair_comm,← A.averageForm_apply]
  ring

end Flows.Anosov.Flow

namespace Flows.Anosov.Equilibrium

/-- In finite dimension continuity of all evaluations
at a point gives continuity of the operator at that point. -/
theorem clm_at {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {x : X} {f : X → E →L[ℝ] F}
    (h : ∀ v, ContinuousAt (fun y => f y v) x) : ContinuousAt f x := by
  let b := Module.finBasis ℝ E
  let e := ((b.constr (M' := F) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hc : ContinuousAt (fun y => e.symm (f y)) x := by
    apply continuousAt_pi.mpr
    intro i
    simpa [e] using h (b i)
  simpa [Function.comp_def] using e.continuous.continuousAt.comp (f := fun y => e.symm (f y)) (x := x) hc

end Flows.Anosov.Equilibrium
end
