module

public import Flows.Anosov.AdaptedMetric.MetricPairs

/-! # Smoothness of a symmetric field by polarization -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open ContinuousLinearMap

/-- Smooth evaluation on fixed vectors gives smoothness
of an operator valued map between finite dimensional spaces. -/
theorem operator_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {x : M} {f : M → E →L[ℝ] F}
    (h : ∀ v, ContMDiffAt I₃ 𝓘(ℝ, F) ∞ (fun y => f y v) x) :
    ContMDiffAt I₃ 𝓘(ℝ, E →L[ℝ] F) ∞ f x := by
  let b := Module.finBasis ℝ E
  let e := ((b.constr (M' := F) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hc : ContMDiffAt I₃ 𝓘(ℝ, Fin (Module.finrank ℝ E) → F) ∞ (fun y => e.symm (f y)) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    simpa [e] using h (b i)
  have he : ContDiff ℝ ∞ e := e.toContinuousLinearMap.contDiff
  simpa [Function.comp_def] using he.contMDiff.contMDiffAt.comp x hc

variable {A} {q : Forms M}

/-- The diagonal on a constant local section is smooth. -/
theorem smooth.local_value (hq : smooth A q) (x : M) (v : Space) :
    letI := A.smooth
    let e := trivializationAt Space TM x
    ContMDiffAt I₃ I₁ ∞ (fun y => q y (e.symmL ℝ y v) (e.symmL ℝ y v)) x := by
  let := A.smooth
  let e := trivializationAt Space TM x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let S := fun y => (⟨y,e.symmL ℝ y v⟩ : T)
  have hc : ContMDiffAt I₃ (I₃).tangent ∞ S x := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e (⟨y,e.symmL ℝ y v⟩ : T)).2 = v
    rw [e.symmL_apply hy,e.apply_mk_symm hy]
  exact (hq.2 _).comp x hc

/-- The smooth positive diagonal determines the full
smooth metric tensor in bundle coordinates. -/
def smooth.metric (hq : smooth A q) (hp : ∀ x v, v ≠ 0 → 0 < q x v v) :
    letI := A.smooth
    ContMDiffRiemannianMetric I₃ ∞ Space TM := by
  let := A.smooth
  refine { inner := q, symm := hq.1, pos := hp, isVonNBounded := ?_, contMDiff := ?_ }
  · intro x
    let := A.metric
    let := FiniteDimensional.proper ℝ (TangentSpace I₃ x)
    exact bounded_ball _ (hp x)
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,operator_at fun v => operator_at fun w => ?_⟩
  let e := trivializationAt Space TM x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hc := ((hq.local_value x (v+w)).sub (hq.local_value x v)).sub (hq.local_value x w)
  have hd : ContDiff ℝ ∞ (fun x : ℝ => x / 2) := contDiff_id.div_const 2
  refine (hd.contMDiff.contMDiffAt.comp x hc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy,← Trivialization.symmL_apply (R := ℝ) _ hy]
  let a := e.symmL ℝ y
  have he : q y (a v) (a w) =
    (q y (a (v+w)) (a (v+w)) - q y (a v) (a v) - q y (a w) (a w)) / 2 := by
    simp only [map_add,add_apply]
    rw [hq.1 y (a w) (a v)]
    ring
  simpa [a,e] using he

end Flows.Anosov.Smoothing
end
