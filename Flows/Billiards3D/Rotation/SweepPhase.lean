import Flows.Billiards3D.Rotation.SweepFlight

/-! # Tilted weights as Lipschitz phase densities -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


open Flows.Framework Motion
variable {T : Table}

/-- Phase volume of a tilted weight.
The estimate is uniform in the observation time. The incoming weight
may couple all three variables. The order is plane, tilt, then time. -/
theorem phase_density (hT : T.FiniteHorizon) (hk : IncomingWeight z δ e B k)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hr : Regular (ball z δ) τ g L)
    (ht : ∀ u ∈ ball z δ, |τ u| ≤ A) (hd : 3*δ+e+(1+A)*(3*(L*δ+e)) < 1/2)
    (hc : ∀ u ∈ ball z δ, ∀ a, ‖a‖ ≤ e →
      ClearSegment T (front F τ g z a u) (velocity F g a u) δ) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 ((mass T).toReal * (10*(1+(A+1))*(2*(1+L)*B))) ∧
      (∀ p, 0 ≤ ρ p) ∧ ∀ t : ℝ, ∀ G : Phase T → ℝ≥0∞, Measurable G →
        (∫⁻ p, ENNReal.ofReal (ρ p) * G ((flow hT).act t p) ∂vol hT) =
          ∫⁻ u, ∫⁻ a, ∫⁻ s, ENNReal.ofReal (k u a s) *
            G ((flow hT).act (t-s) (Motion.project hT (front F τ g z a u,velocity F g a u))) := by
  have hw := shifted_weight hk hl ha hr ht
  let f := raw F (shifted τ g z k)
  have hb := hk.pos
  have hB : 0 < 10*(1+(A+1))*(2*(1+L)*B) := by positivity
  have hf (x : X) : f x ∈ Icc 0 (10*(1+(A+1))*(2*(1+L)*B)) :=
    ⟨(raw_bound F hw x).1,(raw_bound F hw x).2.trans
      (le_mul_of_one_le_left hw.pos.le (by linarith))⟩
  have h := normalized_control (T := T) hf hB (fun _ _ _ hy => raw_gap F hw hy)
  refine ⟨sweepNormalized f,h.1,h.2,fun t G hG => ?_⟩
  have hs (x : X) (hx : f x ≠ 0) : x ∈ Volume.free T := by
    obtain ⟨u,hu,a,ha',s,hs,rfl⟩ := recover_state F hk hx
    have he := (hc u hu a ha').free (t := -s) (by rwa [abs_neg])
    rw [neg_smul,← sub_eq_add_neg] at he
    exact he
  have hm : Measurable (fun p => G ((flow hT).act t p)) := hG.comp ((flow hT).time t)
  rw [normalized_integral hT (raw_meas F hw) (fun x => (hf x).1) hs
    (small_support F hk hr ht hd) hm,raw_integral F hk hl ha hr ht
      (f := fun x => G ((flow hT).act t (Motion.project hT x))) (hm.comp (project_meas hT))]
  refine lintegral_congr fun u => lintegral_congr fun a => lintegral_congr fun s => ?_
  by_cases h0 : k u a s = 0
  · simp [h0]
  obtain ⟨hu,ha',hs'⟩ := hk.support _ _ _ h0
  rw [(hc u hu a ha').observe hT (unit F (inside (hr.small _ hu) (ha'.trans hk.tilt))).1 hs' t]

end Flows.Billiards3D.Front.Rotation
