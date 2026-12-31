import Flows.Billiards3D.Transport.EndLocalReturn
import Flows.Billiards3D.Rotation.RotationOrbitSupport

/-! # Local Lipschitz bounds for derivatives of the section maps -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.History
open Guard

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f : A → B} {g : B → D} {x : A}

/-- Local Lipschitz bound near a point. -/
def LocalLip (f : A → B) (x : A) := ∃ s ∈ 𝓝 x, ∃ C, LipschitzOnWith C f s

/-- Local bound from a continuous derivative. -/
theorem of_c1 (h : ContDiffAt ℝ 1 f x) : LocalLip f x := by
  obtain ⟨C,s,hs,hC⟩ := h.exists_lipschitzOnWith
  exact ⟨s,hs,C,hC⟩

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ D] in
/-- Transfer of a local bound. -/
theorem LocalLip.congr {k : A → B} (h : LocalLip f x) (e : f =ᶠ[𝓝 x] k) :
    LocalLip k x := by
  obtain ⟨s,hs,C,hC⟩ := h
  refine ⟨s ∩ {y | f y = k y},inter_mem hs e,C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rw [← show f y = k y from hy.2,← show f z = k z from hz.2]
  exact hC.dist_le_mul y hy.1 z hz.1

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ D] in
/-- Composition on smaller neighborhoods. -/
theorem LocalLip.comp (h : LocalLip g (f x)) (k : LocalLip f x) : LocalLip (g ∘ f) x := by
  obtain ⟨s,hs,C,hC⟩ := k
  obtain ⟨t,ht,K,hK⟩ := h
  have hf := (hC.continuousOn x (mem_of_mem_nhds hs)).continuousAt hs
  exact ⟨s ∩ f ⁻¹' t,inter_mem hs (hf ht),_,hK.comp (hC.mono inter_subset_left)
    (fun _ hy => hy.2)⟩

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ D] in
/-- Simultaneous local bounds. -/
theorem LocalLip.pair {k : A → D} (h : LocalLip f x) (hk : LocalLip k x) :
    LocalLip (fun y => (f y,k y)) x := by
  obtain ⟨s,hs,C,hC⟩ := h
  obtain ⟨t,ht,K,hK⟩ := hk
  exact ⟨s ∩ t,inter_mem hs ht,_,(hC.mono inter_subset_left).prodMk (hK.mono inter_subset_right)⟩

/-- Continuous differentiability with Lipschitz derivative. -/
def Smooth (f : A → B) (x : A) :=
  ContDiffAt ℝ 1 f x ∧ LocalLip (fderiv ℝ f) x

/-- Twice continuously differentiable maps. -/
theorem of_c2 (h : ContDiffAt ℝ 2 f x) : Smooth f x :=
  ⟨h.of_le (by norm_num),of_c1 (h.fderiv_right (by norm_num))⟩

/-- Regularity of successive maps. -/
theorem Smooth.comp (h : Smooth g (f x)) (k : Smooth f x) : Smooth (g ∘ f) x := by
  refine ⟨h.1.comp x k.1,?_⟩
  have hc : ContDiff ℝ 1 (fun p : (B →L[ℝ] D) × (A →L[ℝ] B) => p.1.comp p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  refine ((of_c1 hc.contDiffAt).comp ((h.2.comp (of_c1 k.1)).pair k.2)).congr ?_
  filter_upwards [k.1.eventually (by simp),k.1.continuousAt.eventually
    (h.1.eventually (by simp))] with y hy hz
  exact (fderiv_comp y (hz.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)).symm

/-- Joint regularity of two components. -/
theorem Smooth.pair {k : A → D} (h : Smooth f x) (hk : Smooth k x) :
    Smooth (fun y => (f y,k y)) x := by
  refine ⟨h.1.prodMk hk.1,?_⟩
  let c : ((A →L[ℝ] B) × (A →L[ℝ] D)) ≃L[ℝ] A →L[ℝ] B × D := ContinuousLinearMap.prodL ℝ
  have hc : ContDiff ℝ 1 c := c.contDiff
  refine ((of_c1 hc.contDiffAt).comp (h.2.pair hk.2)).congr ?_
  filter_upwards [h.1.eventually (by simp),hk.1.eventually (by simp)] with y hy hz
  exact (((hy.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv).symm

/-- Local replacement of a branch. -/
theorem Smooth.congr {k : A → B} (h : Smooth f x) (e : f =ᶠ[𝓝 x] k) : Smooth k x := by
  refine ⟨h.1.congr_of_eventuallyEq e.symm,h.2.congr ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e] with y hy
  exact (show f =ᶠ[𝓝 y] k from hy).fderiv_eq

end Flows.Billiards3D.Front.Rotation.History
