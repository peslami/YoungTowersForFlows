module

public import Flows.Anosov.Visits.RelativeFlightVolume
public import Flows.Anosov.Geometry.DiskTrajectory
public import Flows.Anosov.Visits.VisitsDivergence

/-! # Differentiation of the spatial derivative -/

@[expose] public section
open Set Filter Manifold Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {V : Volume M} {x : Coordinates}

/-- Time derivative of the spatial derivative.
Differentiate the integral curve with respect to its initial condition at time zero. -/
theorem spatial_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {g : E → ℝ → E} {x : E}
    (hg : LocalFlow.IntegralCurves f g x) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y => g y 0) x = ContinuousLinearMap.id ℝ E ∧
    HasDerivAt (fun t => fderiv ℝ (fun y => g y t) x) (fderiv ℝ f x) 0 := by
  obtain ⟨U,V,T,K,hx,h⟩ := hg.tube (HolderDerivative.of_two zero_le_one le_rfl hf) zero_lt_one
  obtain ⟨W,hw⟩ := h.linearize
  have ht : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos h.time,h.time⟩
  have he : (fun t => fderiv ℝ (fun y => g y t) x) =ᶠ[𝓝 0] W x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t h'
    have hi : HasFDerivAt (fun y => (y,t))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    refine ((h.joint hw hx h').comp x hi).fderiv.trans ?_
    ext v
    simp [LocalFlow.total]
  have h₀ := (hw x hx).1
  have hd := ((hw x hx).2 0 (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [h.start x hx,h₀,ContinuousLinearMap.comp_id] at hd
  exact ⟨he.self_of_nhds.trans h₀,hd.congr_of_eventuallyEq he⟩

/-- Regularity of the determinant.
Use the polynomial formula in finite dimension. -/
theorem smooth_det :
    ContDiff ℝ 2 (fun W : Coordinates →L[ℝ] Coordinates => W.det) := by
  let e := Module.finBasisOfFinrankEq (R := ℝ) (M := Coordinates)
    (show Module.finrank ℝ Coordinates = 3 by simp [Coordinates,Module.finrank_prod])
  have he (W : Coordinates →L[ℝ] Coordinates) :
      W.det = e.det (W.toLinearMap ∘ e) := by
    rw [e.det_comp,e.det_self,mul_one]
  simp only [he,Module.Basis.det_apply,Matrix.det_apply,Module.Basis.toMatrix_apply,
    Function.comp_apply,ContinuousLinearMap.coe_coe]
  have hc (i j : Fin 3) : ContDiff ℝ 2 (fun W : Coordinates →L[ℝ] Coordinates =>
      e.repr (W (e i)) j) :=
    (e.coord j).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  fun_prop

end Flows.Anosov.Visits
