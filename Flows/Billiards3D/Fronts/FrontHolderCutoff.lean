import Flows.Billiards3D.Mixing.LayerTest

/-! # Observation tests at the collision layer -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

/-- Variation of the position cutoff.
The distance to the scatterers changes by at most the elapsed time,
even on an orbit segment containing a collision. -/
theorem cutoff_test (hl : LipschitzWith 1 d)
    (he : ∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers)
    (hd : 0 < δ) (hs : δ ≤ 1) :
    FlowTest (flow h) (1/δ) (cutoff d δ) := by
  refine ⟨(one_le_div hd).mpr hs,fun x => ?_,fun x y => ?_,fun x s => ?_⟩
  · rw [abs_of_nonneg (cutoff_range _ _ x).1]
    exact (cutoff_range _ _ x).2
  · simpa only [Real.norm_eq_abs,rpow_one] using
      (cutoff_lip hl hd hs (le_refl (1:ℝ))).variation x y
  unfold cutoff
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp; positivity))
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hd,abs_sub_comm,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (signed h he x s).1 hd.le

/-- Inner part of the layer. -/
theorem cutoff_one (hd : 0 < δ) {p : Phase T} (hp : d p ≤ 2*δ) :
    cutoff d δ p = 1 := by
  unfold cutoff
  exact min_eq_right (le_max_of_le_left ((le_div_iff₀ hd).mpr (by linarith)))

/-- From a spatial bound to a flow test.
The observation vanishes at distances at most twice the width.
During a short time either both values vanish or there is a free flight. -/
theorem off_layer_test (he : ∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers)
    (hd : 0 < δ) (hs : δ ≤ 1) (hb : ∀ x, |g x| ≤ 1)
    (hl : ∀ x y, |g x - g y| ≤ 2/δ * dist x y)
    (hz : ∀ x, d x ≤ 2*δ → g x = 0) :
    FlowTest (flow h) (2/δ) g := by
  refine ⟨(one_le_div hd).mpr (by linarith),hb,hl,?_⟩
  intro x s
  by_cases ht : δ ≤ |s|
  · refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith
  obtain ⟨hk,hf⟩ := signed h he x s
  by_cases hp : |s| < d x
  · exact (hl _ _).trans (mul_le_mul_of_nonneg_left (hf hp) (by positivity))
  rw [hz _ (by linarith only [ht,hp,(abs_le.mp hk).2]),hz x (by linarith),sub_self,abs_zero]
  positivity

end Flows.Billiards3D.Front
