module

public import Flows.Framework.Criteria.Gauge
public import Flows.Framework.Displacement.Displacement

/-! # The geometric estimates for Proposition 4.1

For fixed pasts the quotient in the gauge is continuous in the two futures.
This yields Borel measurability directly, with no regularity assumption in
the stable variable. -/
open scoped ENNReal
open Filter Topology

@[expose] public section

namespace Flows.Framework

variable {X Y : Type*}

/-- Continuous sections. This is the future-coordinate
estimate in (F3) at each fixed past. -/
theorem continuous_shift [MetricSpace X] (s : X → Y → ℝ) {C ζ : ℝ} (hζ : 0 < ζ)
    (hs : ∀ x x' y, |s x y - s x' y| ≤ C * dist x x' ^ ζ) (y : Y) :
    Continuous fun x => s x y := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous fun z : X => C * dist z x ^ ζ :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ => .inr hζ.le)
  refine squeeze_zero (g := fun z => C * dist z x ^ ζ) (fun _ => dist_nonneg) (fun z => ?_) ?_
  · rw [Real.dist_eq]
    exact hs z x y
  · simpa [Real.zero_rpow hζ.ne'] using hc.tendsto x

/-- Displacement magnitude. We embed the absolute value
in the extended nonnegative reals before forming the quotient. -/
noncomputable def magnitude (s : X → Y → ℝ) (x x' : X) (y v : Y) : ℝ≥0∞ :=
  ENNReal.ofReal |displacement s x x' y v|

/-- Coincident pasts. The alternating differences cancel. -/
theorem magnitude_diag (s : X → Y → ℝ) (x x' : X) (y : Y) :
    magnitude s x x' y y = 0 := by
  simp [magnitude, displacement, sub_eq_add_neg, add_assoc]

variable [MetricSpace Y]

/-- Powered distance. The exponent is that of (F5*). -/
noncomputable def powerDist (η : ℝ) (y v : Y) : ℝ≥0∞ :=
  ENNReal.ofReal (dist y v ^ η)

/-- Distinct pasts. Off the diagonal the denominator is positive. -/
theorem powerDist_ne (η : ℝ) (y v : Y) (hne : y ≠ v) : powerDist η y v ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (dist_pos.mpr hne) η)).ne'

/-- Unit diameter. The powered distance remains bounded by one. -/
theorem powerDist_le {η : ℝ} (hη : 0 < η) (hd : ∀ y v : Y, dist y v ≤ 1)
    (y v : Y) : powerDist η y v ≤ 1 := by
  simpa [powerDist] using ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow dist_nonneg (hd y v) hη.le)

/-- Contraction of the powered distance. No injectivity
of the stable map is used. -/
theorem powerDist_contract {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (e : Y → Y) (he : ∀ y v, dist (e y) (e v) ≤ lam * dist y v) (y v : Y) :
    powerDist η (e y) (e v) ≤ ENNReal.ofReal (lam ^ η) * powerDist η y v := by
  have h := Real.rpow_le_rpow dist_nonneg (he y v) hη.le
  rw [Real.mul_rpow hlam.le dist_nonneg] at h
  simpa only [powerDist, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hlam η).le] using
    ENNReal.ofReal_le_ofReal h

/-- Single-box gauge. Its value depends on the two
future coordinates alone. -/
noncomputable def singleGauge (s : X → Y → ℝ) (η : ℝ) : X → X → ℝ≥0∞ :=
  gauge (magnitude s) (powerDist η)

/-- Lower semicontinuity. An arbitrary supremum of the
continuous quotients has open strict superlevel sets. -/
theorem singleGauge_lsc [MetricSpace X] (s : X → Y → ℝ) {C ζ : ℝ} (hζ : 0 < ζ)
    (hs : ∀ x x' y, |s x y - s x' y| ≤ C * dist x x' ^ ζ) (η : ℝ) :
    LowerSemicontinuous fun p : X × X => singleGauge s η p.1 p.2 := by
  unfold singleGauge gauge
  refine lowerSemicontinuous_iSup fun y => lowerSemicontinuous_iSup fun v =>
    lowerSemicontinuous_iSup fun h => Continuous.lowerSemicontinuous ?_
  have hc := continuous_shift s hζ hs
  have hd : Continuous fun p : X × X => displacement s p.1 p.2 y v :=
    ((((hc v).comp continuous_snd).sub ((hc v).comp continuous_fst)).sub
      ((hc y).comp continuous_snd)).add ((hc y).comp continuous_fst)
  simp only [div_eq_mul_inv]
  exact (ENNReal.continuous_mul_const (ENNReal.inv_ne_top.mpr (powerDist_ne η y v h))).comp
    (ENNReal.continuous_ofReal.comp hd.abs)

/-- Borel measurability. This also suffices for the completion
of every Borel measure on pairs of futures. -/
theorem singleGauge_measurable [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (s : X → Y → ℝ) {C ζ : ℝ} (hζ : 0 < ζ)
    (hs : ∀ x x' y, |s x y - s x' y| ≤ C * dist x x' ^ ζ) (η : ℝ) :
    Measurable fun p : X × X => singleGauge s η p.1 p.2 :=
  (singleGauge_lsc s hζ hs η).measurable

end Flows.Framework
