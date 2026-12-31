import Flows.Framework.Plaques.HolderEnvelope

/-! # VisitBand -/

open MeasureTheory Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Flight
variable {a b A D e s L : ℝ}

/-- A constant on one closed time interval,
extended by zero. -/
def pulse (a b D : ℝ) := (Icc a b).indicator (fun _ => D)

/-- Pulse integrable. -/
theorem pulse_integrable (a b D : ℝ) : Integrable (pulse a b D) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

/-- Pulse mass. -/
theorem pulse_mass (hab : a ≤ b) (D : ℝ) :
    ∫ t, pulse a b D t = (b-a)*D := by
  rw [pulse,integral_indicator_const _ measurableSet_Icc,smul_eq_mul,volume_real_Icc_of_le hab]

/-- Pulse nonneg. -/
theorem pulse_nonneg (a b : ℝ) (hd : 0 ≤ D) (s : ℝ) : 0 ≤ pulse a b D s :=
  indicator_nonneg (fun _ _ => hd) _

/-- Majorant on one flight. The end intervals
account for an earlier or a later reflection on the other orbit. -/
def band (a b A D e s : ℝ) :=
  pulse a b (D*e) s + pulse a (a+A*e) 4 s + pulse (b-A*e) b 4 s

/-- Band integrable. -/
theorem band_integrable (a b A D e : ℝ) : Integrable (band a b A D e) :=
  ((pulse_integrable _ _ _).add (pulse_integrable _ _ _)).add (pulse_integrable _ _ _)

/-- Band nonneg. -/
theorem band_nonneg (a b A : ℝ) (hd : 0 ≤ D) (he : 0 ≤ e) (s : ℝ) :
    0 ≤ band a b A D e s :=
  add_nonneg (add_nonneg (pulse_nonneg _ _ (mul_nonneg hd he) _)
    (pulse_nonneg _ _ (by norm_num) _)) (pulse_nonneg _ _ (by norm_num) _)

/-- The total integral of a majorant is bounded by
the flight length times the interior bound plus both end terms. -/
theorem band_integral (hab : a ≤ b) (hl : b-a ≤ L)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (he : 0 ≤ e) :
    (∫ s, band a b A D e s) ≤ (L*D+8*A)*e := by
  have h := mul_nonneg ha he
  have hp : Integrable (fun s => pulse a b (D*e) s + pulse a (a+A*e) 4 s) :=
    (pulse_integrable a b (D*e)).add (pulse_integrable a (a+A*e) 4)
  unfold band
  rw [integral_add hp
      (pulse_integrable _ _ _),integral_add (pulse_integrable _ _ _) (pulse_integrable _ _ _),
    pulse_mass hab,pulse_mass (le_add_of_nonneg_right h),pulse_mass (sub_le_self _ h)]
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hd he)]

/-- On the interior it is enough to check the smaller
bound. Overlap of the end intervals is allowed. -/
theorem band_bound {x : ℝ} (hs : s ∈ Ico a b) (hd : 0 ≤ D) (he : 0 ≤ e)
    (hx : x ≤ 4) (h : a+A*e < s → s < b-A*e → x ≤ D*e) :
    x ≤ band a b A D e s := by
  have h₁ := pulse_nonneg a (a+A*e) (by norm_num : (0:ℝ) ≤ 4) s
  have h₂ := pulse_nonneg (b-A*e) b (by norm_num : (0:ℝ) ≤ 4) s
  have h₃ := pulse_nonneg a b (mul_nonneg hd he) s
  unfold band
  rcases le_or_gt s (a+A*e) with h₀|h₀
  · have hv : pulse a (a+A*e) 4 s = 4 := indicator_of_mem (mem_Icc.mpr ⟨hs.1,h₀⟩) _
    linarith only [hv,h₂,h₃,hx]
  rcases le_or_gt (b-A*e) s with h₄|h₄
  · have hv : pulse (b-A*e) b 4 s = 4 := indicator_of_mem (mem_Icc.mpr ⟨h₄,hs.2.le⟩) _
    linarith only [hv,h₁,h₃,hx]
  have hv : pulse a b (D*e) s = D*e := indicator_of_mem (mem_Icc.mpr ⟨hs.1,hs.2.le⟩) _
  linarith only [hv,h₁,h₂,h h₀ h₄]

end Flows.Billiards3D.Section.Flight
