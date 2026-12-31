import Flows.Billiards3D.Rotation.SweepTransfer

/-! # Local parametrizations in the change of variables -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
local notation "Y" => E2 × E2 × ℝ


variable {M : Type} [MeasurableSpace M] {μ : Measure M} {ρ : M → ℝ}
  {P : M → M} {W : Y → M}


/-- Use a measurable representative on the support. -/
theorem image_local {W' : Y → M} (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    (hr : Measurable ρ) (hn : ∀ p, 0 ≤ ρ p) (hP : Measurable P) (hw : Measurable W')
    (hs : ∀ u, m u ≠ 0 → ∀ a s, W' (u,a,s) = W (u,a,s))
    (he : ∀ G : M → ℝ≥0∞, Measurable G →
      (∫⁻ p, ENNReal.ofReal (ρ p) * G (P p) ∂μ) =
        ∫⁻ u, ∫⁻ a, ∫⁻ s, ENNReal.ofReal (m u*ψ a*κ s) * G (W (u,a,s)))
    {G : M → ℝ} (hg : Measurable G) {D : ℝ} (hb : ∀ p, |G p| ≤ D) :
    (∫ p, ρ p * G (P p) ∂μ) = ∫ a, ψ a * ∫ s, κ s * ∫ u, m u * G (W (u,a,s)) := by
  have H := image_eq (μ := μ) hm hp hk hr hP hw (by
    intro g h
    rw [he g h]
    refine lintegral_congr fun u => lintegral_congr fun a => lintegral_congr fun s => ?_
    by_cases hu : m u = 0
    · simp [hu]
    rw [hs u hu])
  rw [image_real hm hp hk hr hn hP hw H hg hb]
  congr 1
  funext a
  congr 2
  funext s
  congr 2
  funext u
  by_cases hu : m u = 0
  · simp [hu]
  rw [hs u hu]

/-- A measurable representative of the observation map. -/
theorem representative {T : Table} (hT : T.FiniteHorizon) (F : Plane) (t : ℝ)
    {z : E2} {δ L : ℝ} {τ : E2 → ℝ} {g : E2 → E2} (hr : Regular (ball z δ) τ g L) :
    ∃ W : Y → Motion.Phase T, Measurable W ∧ ∀ u ∈ ball z δ, ∀ a s,
      W (u,a,s) = (Motion.flow hT).act (t-s)
        (Motion.project hT (front F τ g z a u,velocity F g a u)) := by
  classical
  let D := ball z δ
  let r := D.piecewise τ 0
  let b := D.piecewise g 0
  have ht : Measurable r := ContinuousOn.measurable_piecewise
    (fun x hx => (hr.smooth x hx).2.continuousAt.continuousWithinAt)
    continuous_zero.continuousOn measurableSet_ball
  have hg : Measurable b := ContinuousOn.measurable_piecewise
    (fun x hx => (hr.smooth x hx).1.continuousAt.continuousWithinAt)
    continuous_zero.continuousOn measurableSet_ball
  refine ⟨fun x => (Motion.flow hT).act (t-x.2.2)
    (Motion.project hT (front F r b z x.2.1 x.1,velocity F b x.2.1 x.1)),?_,?_⟩
  · have hv : Measurable (fun x : Y => velocity F b x.2.1 x.1) := by
      unfold velocity lift altitude slope
      fun_prop
    have hq : Measurable (fun x : Y => front F r b z x.2.1 x.1) := by
      refine (show Measurable (fun x : Y => F.Q x.1) by unfold Plane.Q; fun_prop).sub
        (Measurable.smul (show Measurable (fun x : Y => time r z x.2.1 x.1) by
          unfold time; fun_prop) hv)
    have hs : Measurable (fun x : Y => t-x.2.2) := by fun_prop
    have hm := (Motion.flow hT).measurable.comp (hs.prodMk ((Motion.project_meas hT).comp
      (hq.prodMk hv)))
    exact hm
  · intro u hu a s
    simp only [front,velocity,slope,time,r,b,D,Set.piecewise,hu,ite_true]

end Flows.Billiards3D.Front.Rotation
