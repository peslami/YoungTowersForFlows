import Flows.Billiards3D.Rotation.SweepUnfold
import Flows.Framework.Plaques.HolderEnvelope

/-! # Normalization after projection to the phase space -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open Flows.Billiards3D.Motion Flows.Billiards3D.Volume
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
local notation "X" => E3 × E3
local notation "Λ" => Measure.prod (volume : Measure E3) area
variable {T : Table}

open Flows.Framework

/-- Total mass of the unnormalized phase measure. -/
def mass (T : Table) := volume.restrict (freeCell T) univ * area univ

/-- Positive finite mass. -/
theorem mass_bounds (hT : T.FiniteHorizon) : mass T ≠ 0 ∧ mass T ≠ ∞ := by
  have he : mass T = T.cellMeasure univ * ENNReal.ofReal (meanTime T) := by
    rw [mean_ratio hT,ENNReal.mul_inv_cancel_left (cell_ne_zero hT) cell_lt_top.ne]
    rfl
  rw [he]
  exact ⟨mul_ne_zero (cell_ne_zero hT) (ENNReal.ofReal_pos.mpr (mean_time hT).2).ne',
    ENNReal.mul_ne_top cell_lt_top.ne ENNReal.ofReal_ne_top⟩

/-- The projected normalized density. -/
def sweepNormalized (f : X → ℝ) (p : Phase T) :=
  (mass T).toReal * periodic f (Motion.lift p)

/-- The normalized Lipschitz bound. -/
theorem normalized_control {B : ℝ} {f : X → ℝ} (hf : ∀ x, f x ∈ Icc 0 B) (hB : 0 < B)
    (hl : ∀ x y : X, ‖x.2‖ = 1 → ‖y.2‖ = 1 → f x-f y ≤ B * dist x y) :
    HolderControl (sweepNormalized (T := T) f) 1 ((mass T).toReal * B) ∧
      ∀ p : Phase T, 0 ≤ sweepNormalized f p := by
  have hn (p : Phase T) : 0 ≤ sweepNormalized f p :=
    mul_nonneg ENNReal.toReal_nonneg (periodic_bounds hf _).1
  refine ⟨⟨by positivity,fun p => ?_,fun p q => ?_⟩,hn⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (hn p)]
    exact mul_le_mul_of_nonneg_left (periodic_bounds hf _).2 ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs,sweepNormalized,sweepNormalized,← mul_sub,abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg,Real.rpow_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨periodic_le hf hB hl p q,by rw [dist_comm]; exact periodic_le hf hB hl q p⟩

end Flows.Billiards3D.Front.Rotation
