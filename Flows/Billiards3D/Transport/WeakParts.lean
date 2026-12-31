import Flows.Billiards3D.Transport.WeakDivergence
import Flows.Billiards3D.Transport.PartsLipschitz

/-! # Local integration by parts in planar coordinates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {U : Set E2} {Z : E2 → E2} {α f : E2 → ℝ}

/-- Extension near a compact set.
A compactly supported extension suffices for the integral of a derivative. -/
theorem compact_extension {K : Set E2} (ho : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ g : E2 → ℝ, LocallyLipschitz g ∧ HasCompactSupport g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨δ,hd,hs'⟩ := hk.exists_cthickening_subset_open ho hs
  obtain ⟨C,hC⟩ := (hf.mono hs').exists_lipschitzOnWith_of_compact hk.cthickening
  obtain ⟨q,hq,he⟩ := hC.extend_real
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0:E2)
  let b : ContDiffBump (0:E2) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  refine ⟨q * b,flux_lip hq.locallyLipschitz
    (fun x _ => (b.contDiff (n := 1)).contDiffAt),b.hasCompactSupport.mul_left,?_⟩
  intro x hx
  have hxb : x ∈ ball (0:E2) b.rIn :=
    closedBall_subset_ball (show r < |r|+1 by linarith [le_abs_self r]) (hr hx)
  filter_upwards [b.eventuallyEq_one_of_mem_ball hxb,ball_mem_nhds x hd] with y hy hxy
  rw [Pi.mul_apply,show b y = 1 from hy,mul_one]
  exact he (thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨x,hx,hxy⟩))

/-- Local differentiability estimate in one direction. -/
theorem partial_integrable (ho : IsOpen U) (hf : LocallyLipschitzOn U f) (v : E2) :
    LocallyIntegrableOn (fun x => fderiv ℝ f x v) U volume := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨g,hg,hc,he⟩ := compact_extension ho hf (isCompact_closedBall x r) hs
  have hi := (integral_gradient hg hc (compact_ae hg hc)).1.apply_continuousLinearMap v
  refine ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
    hi.integrableOn.congr_fun ?_ measurableSet_closedBall⟩
  intro y hy
  exact congrArg (fun d : E2 →L[ℝ] ℝ => d v) (he y hy).fderiv_eq.symm

/-- Scalar component along a fixed direction. -/
theorem component_lip (hz : LocallyLipschitzOn U Z) (v : E2) :
    LocallyLipschitzOn U (fun x => ⟪Z x,v⟫) := by
  simp_rw [real_inner_comm v _]
  intro x hx
  obtain ⟨C,s,hs,hC⟩ := hz hx
  exact ⟨_,s,hs,(innerSL ℝ v).lipschitzWith.comp_lipschitzOnWith hC⟩

/-- Local integrability of the planar divergence. -/
theorem divergence_integrable (ho : IsOpen U) (hz : LocallyLipschitzOn U Z) :
    LocallyIntegrableOn (divergence Z) U volume := by
  unfold divergence
  simp only [Fin.sum_univ_two]
  exact (partial_integrable ho (component_lip hz _) _).add
    (partial_integrable ho (component_lip hz _) _)

/-- One component tested inside an open set. -/
theorem component_parts (ho : IsOpen U) (hf : LocallyLipschitzOn U f)
    (ha : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ U) (v : E2) :
    Integrable (fun x => α x * fderiv ℝ f x v) ∧
    Integrable (fun x => f x * fderiv ℝ α x v) ∧
    (∫ x, α x * fderiv ℝ f x v) = -(∫ x, f x * fderiv ℝ α x v) := by
  obtain ⟨g,hg,hg',he⟩ := compact_extension ho hf hc hs
  obtain ⟨ha',hb',hi⟩ := compact_parts hg hg' (fun _ _ => ha.contDiffAt) v
  have h₁ : (fun x => α x * fderiv ℝ f x v) = fun x => fderiv ℝ g x v * α x := by
    funext x
    by_cases hx : x ∈ tsupport α
    · rw [(he x hx).fderiv_eq,mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h₂ : (fun x => f x * fderiv ℝ α x v) = fun x => g x * fderiv ℝ α x v := by
    funext x
    by_cases hx : x ∈ tsupport α
    · rw [(he x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [h₁,h₂]
  exact ⟨hb',ha',by rw [hi,neg_neg]⟩

/-- Reconstruction in the orthonormal basis. -/
theorem pair_coord (D : E2 →L[ℝ] ℝ) (w : E2) :
    D w = ∑ i : Fin 2, ⟪w,EuclideanSpace.single i (1:ℝ)⟫ * D (EuclideanSpace.single i 1) := by
  have e : w = ∑ i : Fin 2, ⟪w,EuclideanSpace.single i (1:ℝ)⟫ •
      (EuclideanSpace.single i 1 : E2) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two,EuclideanSpace.inner_single_right]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg D e

/-- Local integration by parts.
Only the test has to vanish near the boundary of the chart. -/
theorem divergence_parts (ho : IsOpen U) (hz : LocallyLipschitzOn U Z)
    (ha : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ U) :
    (∫ x in U, α x * divergence Z x) = -(∫ x in U, fderiv ℝ α x (Z x)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)])]
  let v (i : Fin 2) := (EuclideanSpace.single i (1:ℝ) : E2)
  have h i := component_parts ho (component_lip hz (v i)) ha hc hs (v i)
  simp_rw [divergence,Finset.mul_sum,pair_coord (fderiv ℝ α _) (Z _)]
  rw [integral_finsetSum _ (fun i _ => (h i).1),
    integral_finsetSum _ (fun i _ => (h i).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2

end Flows.Billiards3D.Front.Rotation
