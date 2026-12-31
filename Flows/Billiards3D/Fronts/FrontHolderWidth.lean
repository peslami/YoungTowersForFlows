import Flows.Billiards3D.Fronts.FrontHolderChange

/-! # The error at a prescribed width of the collision layer -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → Phase T}
    {f : X → ℝ} {N A c W t : ℝ} {k q : Phase T → ℝ}

/-- The layer estimate at a fixed time.
Testing the cutoff alone controls its integral on the transported front.
The two changes of observation cost two uniform errors and two layer masses. -/
theorem TestBound.at_width (hw : TestBound h ν o f (N*W))
    (h₁ : TestBound h ν o (fun _ => 1) W)
    (hn : ν univ = 1) (ho : Measurable o)
    (hf : AEStronglyMeasurable f ν) (hN : 0 ≤ N) (hb : ∀ᵐ x ∂ν, |f x| ≤ N)
    (hg : HolderControl g α 1) (ha : 0 < α)
    (hk : FlowTest (flow h) (2/δ) k) (hq : FlowTest (flow h) (1/δ) q)
    (he : ∀ p, |g p - k p| ≤ δ^α + q p) (hm : (∫ p, q p ∂vol h) ≤ A*δ) :
    |(∫ x, f x * g (o x) ∂ν) - (∫ x, f x ∂ν) * (∫ p, g p ∂vol h)| ≤
      N * (2*δ^α + 2*A*δ + 3*W/δ) := by
  let _ : IsFiniteMeasure ν := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  have hl := (abs_le.mp (h₁ _ _ hq)).2
  simp [Measure.real,hn] at hl
  have hq' : (∫ x, q (o x) ∂ν) ≤ A*δ + W/δ := by rw [div_eq_mul_inv]; linarith only [hl,hm]
  have h₀ := change_test hn ho hf hN hb hg ha hk hq he
  have h₂ := change_test (vol_unit h) (o := id) measurable_id
    (f := fun _ => 1) aestronglyMeasurable_const (N := 1) zero_le_one
    (Eventually.of_forall (by simp)) hg ha hk hq he
  simp only [one_mul,id_eq] at h₂
  have hi : |∫ x, f x ∂ν| ≤ N := by
    simpa [Measure.real,hn] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := f) (C := N) (by simpa using hb)
  have hd : |(∫ x, f x ∂ν) * (∫ p, k p ∂vol h) -
      (∫ x, f x ∂ν) * (∫ p, g p ∂vol h)| ≤ N*(δ^α + A*δ) := by
    rw [← mul_sub,abs_mul,abs_sub_comm]
    exact mul_le_mul hi (h₂.trans (add_le_add_right hm _)) (abs_nonneg _) hN
  have hx := h₀.trans (mul_le_mul_of_nonneg_left (add_le_add_right hq' _) hN)
  refine (abs_sub_le _ (∫ x, f x * k (o x) ∂ν) _).trans ?_
  refine (add_le_add hx ((abs_sub_le _ _ _).trans (add_le_add (hw _ _ hk) hd))).trans_eq ?_
  ring

end Flows.Billiards3D.Front
