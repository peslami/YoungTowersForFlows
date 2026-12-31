import Flows.Billiards3D.Rectangles.SmallFactors

/-! # SmallDepth -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- A strict decrease in exponent absorbs any fixed
positive multiplier at sufficiently small scales. -/
theorem absorb {b : ℝ} (D : ℝ) (h : a < b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, D * e^b ≤ e^a := by
  have hp := sub_pos.mpr h
  have ht : Tendsto (fun e : ℝ => D * e^(b-a)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
    have h' := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul D
    simpa only [zero_rpow hp.ne',mul_zero] using h'
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)]
    with e he h₁
  have hp' : 0 < e := he
  calc
    D * e^b = D * e^(b-a) * e^a := by rw [mul_assoc,← rpow_add hp',sub_add_cancel]
    _ ≤ e^a := mul_le_of_le_one_left (by positivity) h₁.le

/-- The two depths at side length e.
The second depth is chosen after the metric agreement test. -/
def depth (e : ℝ) := ⌊-log e / 2⌋₊
/-- Shorter. -/
def shorter (c e : ℝ) := ⌊c * depth e⌋₊

/-- The first depth permits every fixed multiple
of the side length in the metric test. -/
theorem radius (D : ℝ) : ∀ᶠ e : ℝ in 𝓝[>] 0, D*e ≤ exp (-(depth e:ℝ)) := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one),absorb D (by norm_num : (1/2:ℝ) < 1)] with e he h₁ h
  have hp : 0 < e := he
  rw [rpow_one] at h
  apply h.trans
  rw [rpow_def_of_pos hp,exp_le_exp]
  have hv : (depth e:ℝ) ≤ -log e / 2 :=
    Nat.floor_le (div_nonneg (neg_nonneg.mpr (log_nonpos hp.le h₁.le)) (by norm_num))
  linarith

end Flows.Billiards3D.Section.Block
