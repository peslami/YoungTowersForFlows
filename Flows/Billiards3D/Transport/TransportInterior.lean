import Flows.Billiards3D.Transport.TransportRead

/-! # The interior correction to the endpoint readings -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

/-- Volume and support of the intermediate tilt labels. -/
theorem interior_mass (z : E2) (hd : 0 < δ) :
    interiorLabels z δ univ = ENNReal.ofReal Real.pi ∧
    ∀ᵐ p ∂interiorLabels z δ, p.1 ∈ ball z δ ∧ p.2 ∈ Ioo (0:ℝ) 1 := by
  have := plane_finite z hd
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  constructor
  · rw [interiorLabels,← univ_prod_univ,Measure.prod_prod,plane_mass z hd,
      Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  have h₁ : ∀ᵐ u ∂planeLabels z δ, u ∈ ball z δ :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _
  exact (Measure.quasiMeasurePreserving_fst.ae h₁).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))

/-- Uniform error from the clock derivative. -/
theorem interior_bound (h : Kernels z δ e C m ψ κ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ha : ‖a‖ ≤ e) (hκ : ContDiff ℝ 1 κ) (hG : ∀ p s, |G p s| ≤ 1) :
    |read (interiorLabels z δ) (seed δ z a m κ) G| ≤ 4*C^2*Real.pi*e := by
  obtain ⟨hm,hs⟩ := interior_mass z hd
  have : IsFiniteMeasure (interiorLabels z δ) := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  have he := (norm_nonneg _).trans ha
  have hk : Integrable (fun s => |deriv κ s|) := by
    have h₀ : HasCompactSupport κ :=
      (isCompact_Icc (a := -δ) (b := δ)).of_isClosed_subset (isClosed_tsupport _) <|
        closure_minimal (fun s hs => abs_le.mp (h.interval s hs)) isClosed_Icc
    exact ((hκ.continuous_deriv le_rfl).integrable_of_hasCompactSupport h₀.deriv).abs
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (integrable_const (4*C^2*e)) _).trans
  · rw [integral_const,Measure.real,hm,ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul]
    exact le_of_eq (by ring)
  filter_upwards [hs] with p hp
  have h₁ : ‖p.1-z‖ ≤ δ := by simpa only [dist_eq_norm] using (mem_ball.mp hp.1).le
  have hv := Rotation.coefficient_bound h₁ ha
  rw [abs_neg] at hv
  apply (norm_integral_le_of_norm_le (hk.const_mul (2*C*(δ*e))) _).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (clock_bound hd h.clock_bound h.interval)
      (by positivity : 0 ≤ 2*C*(δ*e))).trans_eq
    field_simp
    ring
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (hG _ _)).trans
  rw [seed,ite_eq_right hp.2.2.ne,ite_eq_right hp.2.1.ne',abs_mul,abs_mul ⟪a,p.1-z⟫,← mul_assoc |δ^2*m p.1|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (scaled_kernel h hd hc _) hv (abs_nonneg _) (by positivity)) (abs_nonneg _)

end Flows.Billiards3D.Front.Rotation.Transport
