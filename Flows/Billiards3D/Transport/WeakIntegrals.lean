import Flows.Billiards3D.Transport.WeakReturn
import Flows.Billiards3D.Transport.EndLocalAngularSplit
import Flows.Billiards3D.Rotation.RotationOrbitInitialRead
import Flows.Billiards3D.Rotation.SmoothAngular

/-! # Absolute integrability of the signed return terms -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
variable {D : Disk} {d L M : ℝ} {k : ℕ} {κ : ℝ → ℝ} {G : J → ℝ}

/-- Angular test under the clock integral.
The bound on the vector field need hold only almost everywhere for
the interior tilt and plane measure. -/
theorem angular_integrable (hd : 0 < D.δ) (hδ : D.δ ≤ d)
    (hreg : Regular (ball D.z d) D.τ D.g L) (hk : UnitWeight κ)
    (hv : Measurable (D.v k)) (hb : ∀ᵐ p ∂interiorLabels D.z D.δ, ‖D.v k p‖ ≤ M)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    Integrable (fun x : Label × ℝ => κ x.2 * angularTest G (D.label k x.1 x.2) (D.v k x.1))
      ((interiorLabels D.z D.δ).prod volume) := by
  have hμ : IsFiniteMeasure (interiorLabels D.z D.δ) :=
    ⟨(Smoothing.interior_mass D.z hd).trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable κ := .of_integral_ne_zero (by rw [hk.total]; norm_num)
  have hj : Measurable (Function.uncurry (D.label k)) := liftLabel_meas hδ hreg k
  have hf := hg.continuous_fderiv one_ne_zero
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hf
  have he : Measurable (fun x : Label × ℝ => angularTest G (D.label k x.1 x.2) (D.v k x.1)) := by
    have hangle : Continuous (fun y : J × E3 => angularTest G y.1 y.2) := by
      exact (hf.comp continuous_fst).clm_apply
        ((continuous_const.prodMk continuous_snd).prodMk continuous_const)
    exact hangle.measurable.comp (f := fun x : Label × ℝ => (D.label k x.1 x.2,D.v k x.1)) (hj.prodMk (hv.comp measurable_fst))
  refine (hi.comp_snd (interiorLabels D.z D.δ)).mul_bdd he.aestronglyMeasurable
    (c := B*M) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with x hx
  refine ((fderiv ℝ G _).le_of_opNorm_le (hB _) ((0,D.v k x.1),0)).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hB 0))
  simpa [Prod.norm_def] using hx

/-- Cost tested on all labels.
Here the two endpoint copies may be kept in the domain of integration. -/
theorem correction_integrable {b : Label → ℝ}
    (hd : 0 < D.δ) (hδ : D.δ ≤ d) (hreg : Regular (ball D.z d) D.τ D.g L)
    (hk : UnitWeight κ) (hb : Measurable b) (hs : ∀ p, |b p| ≤ M)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    Integrable (fun x : Label × ℝ => b x.1 * κ x.2 * G (D.label k x.1 x.2))
      ((diskLabels D.z D.δ).prod volume) := by
  have hi := cost_integrable (z := D.z) (b := fun _ => b) (n := k) hk hd hb hs
  exact compact_test (j := Function.uncurry (D.label k)) hi (liftLabel_meas hδ hreg k) hg hc

/-- A bounded measurable cost test.
No differentiability of the observable enters this estimate. -/
theorem bounded_correction_integrable {b : Label → ℝ} {B : ℝ}
    (hd : 0 < D.δ) (hδ : D.δ ≤ d) (hreg : Regular (ball D.z d) D.τ D.g L)
    (hk : UnitWeight κ) (hb : Measurable b) (hs : ∀ p, |b p| ≤ M)
    (hg : Measurable G) (hc : ∀ x, |G x| ≤ B) :
    Integrable (fun x : Label × ℝ => b x.1 * κ x.2 * G (D.label k x.1 x.2))
      ((diskLabels D.z D.δ).prod volume) := by
  have hi := cost_integrable (z := D.z) (b := fun _ => b) (n := k) hk hd hb hs
  have hj : Measurable (Function.uncurry (D.label k)) := liftLabel_meas hδ hreg k
  exact hi.mul_bdd (hg.comp hj).aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc _))

end Flows.Billiards3D.Front.Rotation.Transport.Disk
