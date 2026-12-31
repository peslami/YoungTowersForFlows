module

public import Flows.Anosov.Geometry.CurveSolve
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Variation of the local flow -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K η : ℝ} {U V : Set E} {f : E → E} {g : E → ℝ → E}
    {W : E → ℝ → E →L[ℝ] E} {x : E}

/-- Variational field.
Adjoin the equation for the spatial derivative to the vector field. -/
def variation (f : E → E) (p : E × (E →L[ℝ] E)) :=
  (f p.1,(fderiv ℝ f p.1).comp p.2)

/-- Lift of the family.
Compose the linearized flow with the initial linear map. -/
def lifted (g : E → ℝ → E) (W : E → ℝ → E →L[ℝ] E)
    (p : E × (E →L[ℝ] E)) (t : ℝ) :=
  (g p.1 t,(W p.1 t).comp p.2)

/-- Regularity of the variational field.
Differentiate the first component once and apply the result to a linear map. -/
theorem variation_smooth (hf : ContDiffAt ℝ 3 f x) (L : E →L[ℝ] E) :
    ContDiffAt ℝ 2 (variation f) (x,L) :=
  ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp (x,L) contDiffAt_fst).prodMk
    (((hf.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).comp (x,L)
      contDiffAt_fst).clm_comp contDiffAt_snd)

/-- Continuity of the linearized family.
Use the local estimates at time zero. -/
theorem Tube.continuous_linearized (h : Tube f g U V T K η)
    (hw : Linearized f g U T W) (hx : x ∈ U) :
    ContinuousAt (Function.uncurry W) (x,0) := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun z : E × ℝ => K*2 * ‖z.2-0‖) (𝓝 (x,0)) (𝓝 0) := by
    simpa using (((continuous_snd (X := E) (Y := ℝ)).continuousAt
      (x := (x,0))).norm.tendsto.const_mul (K*2))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [continuousAt_fst (h.openU.mem_nhds hx),
    continuousAt_snd (Icc_mem_nhds (neg_neg_of_pos h.time) h.time)] with z hz hs
  change ‖W z.1 z.2 - W x 0‖ ≤ _
  rw [(hw x hx).1,← (hw z.1 hz).1]
  exact h.linear_time hw hz ⟨(neg_neg_of_pos h.time).le,h.time.le⟩ hs

/-- Lifted integral curves.
Differentiate both components of the lifted family. -/
theorem Tube.variation (h : Tube f g U V T K η)
    (hw : Linearized f g U T W) (hx : x ∈ U) (L : E →L[ℝ] E) :
    IntegralCurves (variation f) (lifted g W) (x,L) := by
  let P := fun p : (E × (E →L[ℝ] E)) × ℝ => (p.1.1,p.2)
  have hc : ContinuousAt P ((x,L),0) := continuousAt_fst.fst.prodMk continuousAt_snd
  have ht : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos h.time,h.time⟩
  constructor
  · exact ((h.joint hw hx ht).continuousAt.comp (f := P) hc).prodMk
      (((h.continuous_linearized hw hx).comp (f := P) hc).clm_comp continuousAt_fst.snd)
  filter_upwards [hc.fst (h.openU.mem_nhds hx),hc.snd (isOpen_Ioo.mem_nhds ht)] with z hz hs
  constructor
  · rw [lifted,h.start z.1.1 hz,(hw z.1.1 hz).1,ContinuousLinearMap.id_comp]
  have hh := Icc_mem_nhds hs.1 hs.2
  have hu := (h.curve _ hz _ (Ioo_subset_Icc_self hs)).hasDerivAt hh
  have hv := (((hw _ hz).2 _ (Ioo_subset_Icc_self hs)).1.hasDerivAt hh).clm_comp
    (hasDerivAt_const z.2 z.1.2)
  rw [ContinuousLinearMap.comp_zero,add_zero] at hv
  exact hu.prodMk hv

end Flows.Anosov.Charts.LocalFlow
