module

public import Flows.Anosov.AdaptedMetric.AppendixAveragedMetric

/-! # A continuous contracting metric on the tangent bundle -/

@[expose] public section
open Manifold Bundle MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Evaluate the energy on constant coordinate sections
in a bundle trivialization around the base point. -/
theorem energy_section (T : ℝ) (x : M) (v : Space) :
    letI := A.smooth
    let e := trivializationAt Space (fun y : M => TangentSpace I₃ y) x
    ContinuousAt (fun y => A.averagedEnergy T y (e.symmL ℝ y v)) x := by
  let := A.smooth
  let e := trivializationAt Space (fun y : M => TangentSpace I₃ y) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let S := fun y => (⟨y,e.symmL ℝ y v⟩ : TangentBundle I₃ M)
  have hc : ContinuousAt S x := by
    refine (e.continuousAt_symm_prodMk_left (v := v) hx).congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    unfold S
    rw [Trivialization.symmL_apply _ hy,e.mk_symm hy]
  exact (A.average_continuous T).continuousAt.comp (f := S) (x := x) hc

/-- The continuous Riemannian metric obtained
by integrating pullbacks of the original scalar product. -/
def averageMetric {T : ℝ} (hT : 0 < T) :
    letI := A.smooth
    ContinuousRiemannianMetric Space (fun x : M => TangentSpace I₃ x) := by
  let := A.smooth
  refine {
    inner := A.averageForm T
    symm := A.averagedPair_comm T
    pos := A.form_positive hT
    isVonNBounded := A.form_bounded hT
    continuous := ?_ }
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id,clm_at fun v => clm_at fun w => ?_⟩
  let e := trivializationAt Space (fun y : M => TangentSpace I₃ y) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hc := (((A.energy_section T x (v+w)).sub (A.energy_section T x v)).sub
    (A.energy_section T x w)).div_const 2
  refine hc.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp only [map_add]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy,← Trivialization.symmL_apply (R := ℝ) _ hy]
  simpa [e] using (A.averageForm_polarize T y (e.symmL ℝ y v) (e.symmL ℝ y w)).symm

/-- Length from the diagonal of a bilinear form. -/
def formLength (g : RiemannianMetric (fun x : M => TangentSpace I₃ x))
    (x : M) (v : TangentSpace I₃ x) := Real.sqrt (g.inner x v v)

open Real in
/-- Pass from exponential contraction of squares to the
common contraction base for lengths. -/
theorem length_contraction {u v a t : ℝ} (h : u ≤ exp (-(a*t)) * v) :
    Real.sqrt u ≤ (exp (-a/2)) ^ t * Real.sqrt v := by
  refine (sqrt_le_sqrt h).trans_eq ?_
  rw [sqrt_mul (exp_pos _).le, sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul]
  ring_nf

/-- A continuous Riemannian metric satisfying the
two estimates in CPZ Definition 5.3 for every nonnegative time. -/
theorem contracting_metric :
    letI := A.smooth
    ∃ g : ContinuousRiemannianMetric Space (fun x : M => TangentSpace I₃ x),
      ∃ a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
        let L := formLength g.toRiemannianMetric
        (∀ v ∈ A.stable x, L (A.act t x) (A.push t x v) ≤ a ^ t * L x v) ∧
        (∀ v ∈ A.unstable x, L (A.act (-t) x) (A.push (-t) x v) ≤ a ^ t * L x v) := by
  let := A.smooth
  obtain ⟨T,a,hT,ha,h⟩ := A.averaged_contraction
  refine ⟨A.averageMetric hT,Real.exp (-a/2),⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith)⟩,fun t ht x => ?_⟩
  have he (y : M) (v : TangentSpace I₃ y) :
      formLength (A.averageMetric hT).toRiemannianMetric y v =
        Real.sqrt (A.averagedEnergy T y v) :=
    congrArg Real.sqrt (A.averagedPair_self T y v)
  constructor
  · intro v hv
    rw [he,he]
    exact length_contraction ((h t ht x).1 v hv)
  intro v hv
  rw [he,he]
  exact length_contraction ((h t ht x).2 v hv)

end Flows.Anosov.Flow
end
