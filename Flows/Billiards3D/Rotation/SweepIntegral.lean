import Flows.Billiards3D.Rotation.SweepRecover
import Flows.Billiards3D.Rotation.SweepIdentity
import Flows.Billiards3D.Rotation.SweepNormalized

/-! # Integration of a tilted tube weight -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation




variable {z u u' a a' v v' : E2} {s s' δ e B A L : ℝ}
  {τ : E2 → ℝ} {g : E2 → E2} {k : E2 → E2 → ℝ → ℝ}


local notation "X" => E3 × E3
variable (F : Plane)


local notation "Λ" => Measure.prod (volume : Measure E3) area

/-- The lifted weight integral.
Only local regularity of the arrival time and gradient on the plane disk is needed. -/
theorem raw_integral (hk : IncomingWeight z δ e B k) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hr : Regular (ball z δ) τ g L) (ht : ∀ u ∈ ball z δ, |τ u| ≤ A)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (raw F (shifted τ g z k) x) * f x ∂Λ) =
      ∫⁻ u, ∫⁻ a, ∫⁻ t, ENNReal.ofReal (k u a t) *
        f (front F τ g z a u-t • velocity F g a u,velocity F g a u) := by
  let w := fun x => ENNReal.ofReal (raw F (shifted τ g z k) x) * f x
  have hw : Measurable w := (raw_meas F (shifted_weight hk hl ha hr ht)).ennreal_ofReal.mul hf
  rw [lintegral_prod_symm w hw.aemeasurable]
  trans ∫⁻ p in {p | 0 < ⟪F.N,p⟫}, ∫⁻ q, w (q,p) ∂volume ∂area
  · rw [← lintegral_indicator (measurableSet_lt measurable_const
      (show Measurable (fun p => ⟪F.N,p⟫) by fun_prop))]
    apply lintegral_congr
    intro p
    by_cases hp : 0 < ⟪F.N,p⟫
    · rw [indicator_of_mem (show p ∈ {p | 0 < ⟪F.N,p⟫} from hp)]
    rw [indicator_of_notMem (show p ∉ {p | 0 < ⟪F.N,p⟫} from hp)]
    rw [real_inner_comm p F.N] at hp
    simp [w,raw,hp]
  rw [tube F (f := fun q p => w (q,p)) hw]
  have hm : Measurable (fun x : (E2 × E2) × ℝ =>
      w (F.Q x.1.2+x.2 • lift F x.1.1,lift F x.1.1)) := by
    unfold Plane.Q lift altitude
    fun_prop
  rw [exchange (f := fun v s u => w (F.Q u+s • lift F v,lift F v)) hm]
  apply lintegral_congr
  intro u
  let K := fun u a t => ENNReal.ofReal (k u a t) *
    f (front F τ g z a u-t • velocity F g a u,velocity F g a u)
  have hs (a t) (h : K u a t ≠ 0) : g u+a ∈ ball (0:E2) 1 := by
    obtain ⟨hu,hv,_⟩ := hk.support u a t (fun h' => h (by simp [K,h']))
    rw [mem_ball,dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith [hr.small _ hu,hk.tilt])
  rw [← tilt_integral z (k := K) τ g u hs]
  refine setLIntegral_congr_fun measurableSet_ball fun v hv => lintegral_congr fun s => ?_
  unfold w K
  rw [raw_line F τ g z k hv]
  simp only [front,velocity,slope,add_sub_cancel]
  congr 3
  module

end Flows.Billiards3D.Front.Rotation
