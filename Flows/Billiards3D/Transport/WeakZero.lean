import Flows.Billiards3D.Transport.WeakLabels

/-! # Divergence on the zero set of a planar field -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {U : Set E2} {Y : E2 × ℝ → E2} {b : ℝ}

/-- Derivative on a zero set.
At a zero, both the absolute value and its difference with the function
attain their minimum. Differentiate both on the same set of full measure. -/
theorem zero_derivative_ae {f : E2 → ℝ} (ho : IsOpen U) (hl : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂volume, x ∈ U → f x = 0 → fderiv ℝ f x = 0 := by
  let g := fun u => ‖f u‖
  have hg : LocallyLipschitzOn U g := by
    intro x hx
    obtain ⟨C,S,hs,hc⟩ := hl hx
    exact ⟨_,S,hs,lipschitzWith_one_norm.comp_lipschitzOnWith hc⟩
  filter_upwards [plane_diff_ae ho hl,plane_diff_ae ho hg] with x hf hd hx he
  have hm : IsLocalMin g x := .of_forall fun y => by simp [g,he]
  have hn : IsLocalMin (g-f) x := .of_forall fun y => by
    simpa [g,he] using le_abs_self (f y)
  have h := hn.fderiv_eq_zero
  rwa [fderiv_sub (hd hx) (hf hx),hm.fderiv_eq_zero,zero_sub,neg_eq_zero] at h

/-- Divergence on the zero set at fixed tilt. -/
theorem planeDiv_zero_ae (ho : IsOpen U) (hl : LocallyLipschitzOn U (fun u => Y (u,b))) :
    ∀ᵐ x ∂volume, x ∈ U → Y (x,b) = 0 → planeDiv Y (x,b) = 0 := by
  let v (i : Fin 2) : E2 := EuclideanSpace.single i 1
  filter_upwards [planeDiv_ae ho hl,ae_all_iff.mpr
    (fun i => zero_derivative_ae ho (component_lip hl (v i)))] with x he hd hx hz
  rw [he hx]
  apply Finset.sum_eq_zero
  intro i _
  rw [hd i hx (by simp [hz])]
  rfl

/-- Vanishing for intermediate labels. -/
theorem label_zero_ae {z : E2} {δ : ℝ} (hd : 0 < δ) (hm : Measurable Y)
    (hl : ∀ b ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun x => Y (x,b))) :
    ∀ᵐ p ∂interiorLabels z δ, Y p = 0 → planeDiv Y p = 0 := by
  let _ := plane_finite z hd
  have hs : MeasurableSet {p | Y p = 0 → planeDiv Y p = 0} := by
    simp_rw [imp_iff_not_or]
    exact (measurableSet_eq_fun hm measurable_const).compl.union
      (measurableSet_eq_fun (measurable_planeDiv hm) measurable_const)
  refine (Measure.ae_prod_iff_ae_ae hs).mpr ((Measure.ae_ae_comm
    (p := fun x b => Y (x,b) = 0 → planeDiv Y (x,b) = 0) hs).mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
  exact (planeDiv_zero_ae isOpen_univ (hl b hb).locallyLipschitzOn).mono
    fun x h => h (mem_univ x)

end Flows.Billiards3D.Front.Rotation
