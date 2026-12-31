module

public import Flows.Anosov.Scales.ScalesIntegrableSquare
public import Flows.Anosov.Scales.ScalesOneEnd
public import Flows.Anosov.Scales.ScalesPersistence

/-! # Keeping a large circuit on two stable intervals -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {I Z : Set ℝ} {a b c d p q η C L r : ℝ}

/-- Stable length.
Specify a perturbation size independent of the scale. -/
theorem stable_length (hpq : p < q) (he : 0 < η) (hL : 0 < L) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ q-p ∧ C*r^η ≤ L/4 := by
  have hf : Continuous (fun s : ℝ => C*s^η) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr he.le))
  have hz : C*(0:ℝ)^η < L/4 := by rw [zero_rpow he.ne',mul_zero]; positivity
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp (hf.continuousAt
    (isOpen_Iio.mem_nhds (show C*(0:ℝ)^η ∈ Iio (L/4) from hz)))
  let r := min (q-p) s
  have hr : 0 < r := lt_min (sub_pos.mpr hpq) hs
  have ht : r ∈ closedBall (0:ℝ) s := by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr]
    exact min_le_right _ _
  exact ⟨r,hr,min_le_left _ _,(show C*r^η < L/4 from hs' ht).le⟩

/-- Stable pair.
Retain half of the original value by additivity. -/
theorem stable_pair (ha : a ∈ ball (0:ℝ) U.r) (hb : b ∈ ball (0:ℝ) U.r)
    (hj : Icc p q ⊆ ball (0:ℝ) U.r) (hab : a ≤ b)
    (he : 0 ≤ η) (hc : 0 ≤ C) (hr : 0 < r) (hl : r ≤ q-p) (hs : C*r^η ≤ L/4)
    (hlow : ∃ z ∈ Icc p q, ∃ t ∈ Icc p q,
      L * (b-a) ≤ |(A.coefficients U.b).time a b z t|)
    (hu : ∀ z ∈ Icc p q, ∀ t ∈ Icc p q,
      |(A.coefficients U.b).time a b z t| ≤ C * (b-a) * |t-z|^η) :
    ∃ i j : ℝ, Icc i (i+r) ⊆ Icc p q ∧ Icc j (j+r) ⊆ Icc p q ∧
      ∀ y ∈ Icc i (i+r), ∀ v ∈ Icc j (j+r),
        L * (b-a) / 2 ≤ |(A.coefficients U.b).time a b y v| := by
  obtain ⟨z,hz,t,ht,h⟩ := hlow
  obtain ⟨i,hi,_,hi'⟩ := subinterval hz hr.le hl
  obtain ⟨j,hj',_,hj''⟩ := subinterval ht hr.le hl
  refine ⟨i,j,hi,hj',?_⟩
  intro y hy v hv
  have split (s : ℝ) (hx : s ∈ Icc p q) (u : ℝ) (hu : u ∈ Icc p q)
      (w : ℝ) (hw : w ∈ Icc p q) :
      (A.coefficients U.b).time a b s u =
        (A.coefficients U.b).time a b s w + (A.coefficients U.b).time a b w u := by
    have hJ := hj.trans (inner_labels U)
    have H := sides U
    exact Circulation.Form.split_y _ _ _ _ _ _
      (H.vertical _ (inner_labels U ha) _ (hJ hx) _ (hJ hw))
      (H.vertical _ (inner_labels U ha) _ (hJ hw) _ (hJ hu))
      (H.vertical _ (inner_labels U hb) _ (hJ hx) _ (hJ hw))
      (H.vertical _ (inner_labels U hb) _ (hJ hw) _ (hJ hu))
  have hw := sub_nonneg.mpr hab
  have cut (s : ℝ) (hx : s ∈ Icc p q) (u : ℝ) (h₀ : u ∈ Icc p q) (hd : |u-s| ≤ r) :
      |(A.coefficients U.b).time a b s u| ≤ (L/4)*(b-a) := by
    refine (hu s hx u h₀).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hd he) hc).trans hs) hw
  rw [split z hz t ht y (hi hy),split y (hi hy) t ht v (hj' hv)] at h
  have h' := h.trans ((abs_add_le _ _).trans (add_le_add
    (cut z hz y (hi hy) (hi' _ hy)) ((abs_add_le _ _).trans (add_le_add le_rfl
      (cut v (hj' hv) t ht (by rw [abs_sub_comm]; exact hj'' _ hv))))))
  linarith only [h']

end Flows.Anosov.Scales
