import Flows.Billiards3D.Transport.WeakMeasurable
import Flows.Billiards3D.Transport.WeakParts
import Flows.Billiards3D.Transport.GuardLabels

/-! # Integration by parts on the initial disk with the tilt fixed -/

open Billiard3D MeasureTheory Set Filter Topology Metric Function
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard

variable {z : E2} {δ : ℝ} {Y : E2 → E2} {α : E2 → ℝ}

/-- Localization of a smooth test near the field. -/
theorem localize_test (hk : HasCompactSupport Y)
    (ha : ∀ x ∈ tsupport Y, ContDiffAt ℝ 1 α x) :
    ∃ β : E2 → ℝ, ContDiff ℝ 1 β ∧ HasCompactSupport β ∧
      ∀ x ∈ tsupport Y, β =ᶠ[𝓝 x] α := by
  let U := interior {x | ContDiffAt ℝ 1 α x}
  have hs : tsupport Y ⊆ U := fun x hx =>
    mem_interior_iff_mem_nhds.mpr ((ha x hx).eventually (by simp))
  obtain ⟨r,hr,hu⟩ := hk.isCompact.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨b,hb,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := r) (E := tsupport Y))
    (hk.isCompact.cthickening (r := r/2)).isClosed
    (cthickening_subset_thickening' hr (by linarith : r/2 < r) (tsupport Y))
  have ht : tsupport (b * α) ⊆ cthickening r (tsupport Y) := by
    refine closure_minimal (Subset.trans (support_mul_subset_left _ _) ?_) isClosed_cthickening
    rw [he]
    exact thickening_subset_cthickening _ _
  refine ⟨b*α,contDiff_iff_contDiffAt.mpr ?_,hk.isCompact.cthickening.of_isClosed_subset
    (isClosed_tsupport _) ht,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport (b * α)
    · exact (show ContDiff ℝ 1 b from hb).contDiffAt.mul (interior_subset (hu (ht hx)))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)
  intro x hx
  filter_upwards [isOpen_thickening.mem_nhds
    (self_subset_thickening (half_pos hr) _ hx)] with y hy
  rw [Pi.mul_apply,(h1 y).mp (thickening_subset_cthickening _ _ hy),one_mul]

/-- Support of the planar divergence. -/
theorem divergence_zero {x : E2} (hx : x ∉ tsupport Y) : divergence Y x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun u => ⟪Y u,EuclideanSpace.single i (1:ℝ)⟫) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with u hu
    simp [show Y u = 0 from hu]
  rw [he.fderiv_eq]
  simp

/-- No boundary term for an interior field. -/
theorem disk_parts (hl : LocallyLipschitz Y) (hk : HasCompactSupport Y)
    (hs : tsupport Y ⊆ ball z δ) (ha : ∀ x ∈ tsupport Y, ContDiffAt ℝ 1 α x) :
    (∫ x, fderiv ℝ α x (Y x) ∂planeLabels z δ) =
      -(∫ x, divergence Y x * α x ∂planeLabels z δ) := by
  obtain ⟨β,hb,hc,he⟩ := localize_test hk ha
  have h := divergence_parts isOpen_univ hl.locallyLipschitzOn hb hc (subset_univ _)
  rw [setIntegral_univ,setIntegral_univ,← neg_eq_iff_eq_neg] at h
  symm at h
  unfold planeLabels
  rw [integral_smul_measure,integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [divergence_zero (mt (@hs x) hx)]),← smul_neg]
  congr 1
  convert h using 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport Y
    · dsimp only
      rw [(he x hx).fderiv_eq]
    simp [image_eq_zero_of_notMem_tsupport hx]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport Y
    · dsimp only
      rw [(he x hx).eq_of_nhds,mul_comm]
    simp [divergence_zero hx]

local notation "Label" => E2 × ℝ

/-- Vanishing outside the support at fixed tilt. -/
theorem planeDiv_zero {V : Label → E2} {x : E2} {b : ℝ}
    (hx : x ∉ tsupport (fun u => V (u,b))) : planeDiv V (x,b) = 0 := by
  rw [planeDiv_eq,divergence_zero hx]
  exact (differentiableAt_const (c := (0:E2))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hx)

/-- Integration over intermediate tilts.
The test may depend on any fixed time translation. -/
theorem label_parts {V : Label → E2} {A : Label → ℝ} (hd : 0 < δ)
    (hl : ∀ b ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => V (u,b)))
    (hs : ∀ b ∈ Ioo (0:ℝ) 1, tsupport (fun u => V (u,b)) ⊆ ball z δ)
    (ha : ∀ b ∈ Ioo (0:ℝ) 1, ∀ x ∈ tsupport (fun u => V (u,b)),
      ContDiffAt ℝ 1 (fun u => A (u,b)) x)
    (hi : Integrable (fun p : Label => fderiv ℝ (fun u => A (u,p.2)) p.1 (V p))
      (interiorLabels z δ))
    (hj : Integrable (fun p => planeDiv V p * A p) (interiorLabels z δ)) :
    (∫ p : Label, fderiv ℝ (fun u => A (u,p.2)) p.1 (V p) ∂interiorLabels z δ) =
      -(∫ p, planeDiv V p * A p ∂interiorLabels z δ) := by
  let _ := plane_finite z hd
  unfold interiorLabels
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  have hk : HasCompactSupport (fun u => V (u,b)) :=
    (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport _)
      ((hs b hb).trans ball_subset_closedBall)
  refine (disk_parts (hl b hb) hk (hs b hb) (ha b hb)).trans (congrArg Neg.neg ?_)
  unfold planeLabels
  rw [integral_smul_measure,integral_smul_measure]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [planeDiv_ae isOpen_univ (hl b hb).locallyLipschitzOn] with u hu
  exact congrArg (· * A (u,b)) (hu (mem_univ u)).symm

end Flows.Billiards3D.Front.Rotation
