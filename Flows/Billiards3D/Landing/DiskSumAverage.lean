import Flows.Billiards3D.Landing.DiskSumRead

/-! # Averaging in the time and tilt variables on one disk -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

/-- Observation at a prescribed time shift. -/
def diskValue (hT : T.FiniteHorizon) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z : E2) (m : E2 → ℝ) (G : Phase T → ℝ) (t : ℝ) (v : E2 × ℝ) :=
  ∫ u, m u * G ((flow hT).act (t-v.2)
    (Motion.project hT (front F τ g z v.1 u,velocity F g v.1 u)))

/-- Measurable observation of the disk.
Use a measurable extension in the plane before integration. -/
theorem diskValue_measurable (hT : T.FiniteHorizon) (t : ℝ)
    (hr : Regular (ball z δ) τ g B) (hk : Kernels z δ e C m ψ κ)
    (hg : Measurable G) :
    Measurable (diskValue hT F τ g z m G t) := by
  obtain ⟨W,hW,hw⟩ := representative hT F t hr
  have hm : Measurable (fun p : (E2 × ℝ) × E2 => m p.2 * G (W (p.2,p.1))) :=
    (hk.plane.meas.comp measurable_snd).mul ((hg.comp hW).comp measurable_swap)
  have he : diskValue hT F τ g z m G t = fun v => ∫ u, m u * G (W (u,v)) := by
    funext v
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : m u = 0
    · simp only [hu,zero_mul]
    exact congrArg (fun p => m u * G p) (hw _ (hk.disk _ hu) v.1 v.2).symm
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Time smoothing of the untilted disk. -/
theorem disk_clock_error (hr : Regular (ball z δ) τ g B) (hk : Kernels z δ e C m ψ κ)
    (hg : FlowTest (flow hT) L G) :
    |diskRead hT F τ g z m κ G t 0 - diskValue hT F τ g z m G t (0,0)| ≤ L * δ := by
  have hm := diskValue_measurable (F := F) hT t hr hk hg.measurable
  refine hk.clock.error (f := fun s => diskValue hT F τ g z m G t (0,s))
    (hm.comp (measurable_const.prodMk measurable_id)) ?_
  intro s hs
  obtain ⟨W,hW,hw⟩ := representative hT F t hr
  let f := fun (s : ℝ) (u : E2) => G (W (u,0,s))
  have hf (s : ℝ) : Measurable (f s) :=
    (hg.measurable.comp hW).comp (measurable_id.prodMk measurable_const)
  have hi (s : ℝ) : Integrable (fun u => m u * f s u) := by
    have hi : Integrable m := Integrable.of_integral_ne_zero (by rw [hk.plane.total]; norm_num)
    refine hi.mono' (hk.plane.meas.mul (hf s)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hk.plane.nonneg u)]
    exact mul_le_of_le_one_right (hk.plane.nonneg u) (hg.bound _)
  have he (s : ℝ) : diskValue hT F τ g z m G t (0,s) = ∫ u, m u * f s u := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : m u = 0
    · simp only [hu,zero_mul]
    exact congrArg (fun p => m u * G p) (hw _ (hk.disk _ hu) 0 s).symm
  rw [he,he,← integral_sub (hi s) (hi 0)]
  simp_rw [← mul_sub]
  rw [← sub_zero (∫ u, m u * (f s u - f 0 u))]
  refine hk.plane.error ((hf s).sub (hf 0)) ?_
  intro u hu
  simp only [sub_zero,f,hw u (hk.disk u hu)]
  rw [show t-s = -s+t by ring,(flow hT).add]
  exact (hg.time _ _).trans (mul_le_mul_of_nonneg_left
    (by rw [abs_neg]; exact hk.interval _ hs) (zero_le_one.trans hg.constant))

/-- Integration over the tilts.
Use the comparison for every tilt in the support of the angular density. -/
theorem disk_tilt_error {D : ℝ} (hr : Regular (ball z δ) τ g B)
    (hk : Kernels z δ e C m ψ κ) (hg : FlowTest (flow hT) L G)
    (ha : ∀ a : E2, ‖a‖ ≤ e →
      |diskRead hT F τ g z m κ G t a - diskRead hT F τ g z m κ G t 0| ≤ D) :
    |(∫ a, ψ a * diskRead hT F τ g z m κ G t a) - diskRead hT F τ g z m κ G t 0| ≤ D := by
  have hm := diskValue_measurable (F := F) hT t hr hk hg.measurable
  have hi := (hk.clock.meas.comp measurable_snd).mul hm
  exact hk.angle.error hi.stronglyMeasurable.integral_prod_right'.measurable
    (fun a h => ha a (hk.cone _ h))

end Flows.Billiards3D.Front.Rotation
