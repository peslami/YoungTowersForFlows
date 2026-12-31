import Flows.Billiards3D.Transport.TransportHistory

/-! # Integrability and construction of the evolution from the correction coefficients -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

local notation "Label" => E2 × ℝ
variable {χ b : ℕ → Label → ℝ} {A B q θ : ℝ}

/-- Absolute clock mass of a correction. -/
theorem cost_size (h : UnitWeight κ) (n : ℕ) (p : Label) :
    size (cost b κ n p) = |b n p| := by
  simp only [size,cost,abs_mul,abs_of_nonneg (h.nonneg _),integral_const_mul,h.total,mul_one]

/-- Integrability of a bounded correction. -/
theorem cost_integrable (h : UnitWeight κ) (hd : 0 < δ) {n : ℕ}
    (hb : Measurable (b n)) {M : ℝ} (hs : ∀ p, |b n p| ≤ M) :
    Integrable (Function.uncurry (cost b κ n)) ((diskLabels z δ).prod volume) := by
  have := label_finite z hd
  have hi : Integrable κ := Integrable.of_integral_ne_zero (by rw [h.total]; norm_num)
  have hm : Measurable (Function.uncurry (cost b κ n)) :=
    (hb.comp measurable_fst).mul (h.meas.comp measurable_snd)
  apply ((hi.const_mul M).comp_snd (diskLabels z δ)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,Function.uncurry_apply_pair,cost,abs_mul,abs_of_nonneg (h.nonneg _)]
  exact mul_le_mul_of_nonneg_right (hs _) (h.nonneg _)

/-- Integrability at every stage. -/
theorem iterate_integrable (h : Kernels z δ e C m ψ κ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ha : ‖a‖ ≤ e) (he : e ≤ 1) (hk : ContDiff ℝ 1 κ)
    (hf : ∀ n, Measurable (χ n)) (hr : ∀ n p, χ n p ∈ Icc (0:ℝ) 1)
    (hb : ∀ n, Integrable (Function.uncurry (cost b κ n)) ((diskLabels z δ).prod volume))
    (n : ℕ) : Integrable (Function.uncurry (iterate χ b δ z a m κ n))
      ((diskLabels z δ).prod volume) := by
  induction n with
  | zero => exact (seed_bounds h hd hc ha he hk).1
  | succ n ih =>
    have hi := tested ih (g := fun p _ => χ n p) ((hf n).comp measurable_fst)
      (fun p _ => by rw [abs_of_nonneg (hr _ _).1]; exact (hr _ _).2)
    refine (hi.sub (hb n)).congr ?_
    filter_upwards with p
    exact congrArg (fun r => r-cost b κ n p.1 p.2) (mul_comm _ _)

/-- All hypotheses of the signed recurrence. -/
theorem evolution (h : Kernels z δ e C m ψ κ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ha : ‖a‖ ≤ e) (he : e ≤ 1) (hk : ContDiff ℝ 1 κ)
    (hq : q ∈ Ico (0:ℝ) 1) (ht : θ ∈ Ico (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ n, Measurable (χ n)) (hr : ∀ n p, χ n p ∈ Icc (0:ℝ) 1)
    (hl : ∀ n, (diskLabels z δ).real {p | χ n p ≠ 1} ≤ A*Real.sqrt (e/δ)*θ^n)
    (hb : ∀ n, Measurable (b n)) (hs : ∀ n p, |b n p| ≤ B*Real.sqrt (e/δ)*q^n) :
    Evolution (diskLabels z δ) χ (iterate χ b δ z a m κ) (cost b κ)
      (Real.sqrt (e/δ)) q θ (2*C*(1+2*C)) B A := by
  have := label_finite z hd
  have hi (n) := cost_integrable (z := z) h.clock hd (hb n) (hs n)
  have hj := iterate_integrable h hd hc ha he hk hf hr hi
  refine ⟨Real.sqrt_nonneg _,hq,ht,⟨by positivity,hB,hA⟩,fun n => ae_of_all _ (hr n),
    fun n => (measurableSet_eq_fun (hf n) measurable_const).compl,hl,?_,?_,?_,
    fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl⟩
  · exact ae_of_all _ fun p => ((seed_bounds h hd hc ha he hk).2 p).2
  · exact fun n => ae_of_all _ fun p => (cost_size h.clock n p).trans_le (hs n p)
  · exact fun n => (hj n).prod_right_ae.and (hi n).prod_right_ae

end Flows.Billiards3D.Front.Rotation.Transport
