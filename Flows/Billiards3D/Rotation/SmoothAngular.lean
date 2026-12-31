import Flows.Billiards3D.Transport.GuardRelative
import Flows.Billiards3D.Transport.GuardLabels
import Flows.Billiards3D.Rotation.SweepProduct
import Flows.Billiards3D.Rotation.SmoothLimit

/-! # Angular estimates on the interior labels -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

open Guard
local notation "Label" => E2 × ℝ
variable {z : E2} {δ E B : ℝ} {κ : ℝ → ℝ}
    {a : Label → E3} {j : Label × ℝ → J}

/-- Mass of the interior labels.
The time density has integral one and the tilt interval has length one. -/
theorem interior_mass (z : E2) (hd : 0 < δ) :
    interiorLabels z δ univ = ENNReal.ofReal Real.pi := by
  rw [interiorLabels,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one,plane_mass z hd]

/-- Testing the transported angular vector.
The bound on the derivative is needed only on the retained states. -/
theorem angular_bound (hd : 0 < δ) (hk : UnitWeight κ)
    (ha : ∀ᵐ p ∂interiorLabels z δ, ‖a p‖ ≤ E)
    (hs : ∀ᵐ x ∂(interiorLabels z δ).prod volume, a x.1 ≠ 0 → κ x.2 ≠ 0 → j x ∈ K)
    {H : J → ℝ} (hb : 0 < B) (h : ∀ x ∈ K, ∀ v, |angularTest H x v| ≤ B*‖v‖) :
    |∫ x, κ x.2 * angularTest H (j x) (a x.1) ∂(interiorLabels z δ).prod volume| ≤
      B*(Real.pi*E) := by
  let _ : IsFiniteMeasure (interiorLabels z δ) :=
    ⟨(interior_mass z hd).trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable κ := Integrable.of_integral_ne_zero (by rw [hk.total]; norm_num)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hi.comp_snd (interiorLabels z δ)).const_mul (B*E)) ?_).trans_eq ?_
  · filter_upwards [hs,Measure.quasiMeasurePreserving_fst.ae ha] with x hx hu
    change ‖a x.1‖ ≤ E at hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hk.nonneg _),mul_comm (B*E)]
    by_cases hv : κ x.2 = 0
    · rw [hv,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hk.nonneg _)
    by_cases hz : a x.1 = 0
    · rw [hz,angularTest,show ((0,(0:E3)),(0:ℝ)) = (0:J) from rfl,map_zero,abs_zero]
      exact mul_nonneg hb.le ((norm_nonneg _).trans hu)
    exact (h _ (hx hz hv) _).trans (mul_le_mul_of_nonneg_left hu hb.le)
  rw [integral_prod_mul (fun _ => B*E) κ,integral_const,hk.total,
    Measure.real,interior_mass z hd,ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul]
  ring

end Flows.Billiards3D.Front.Smoothing
