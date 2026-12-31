import Flows.Billiards3D.Transport.TransportEvolution

/-! # Scale-independent endpoint comparison -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

local notation "Label" => E2 × ℝ
variable {χ b : ℕ → Label → ℝ} {A B q θ : ℝ}

/-- Absorption of the initial clock error. -/
theorem root_scale (hd : δ ∈ Ioc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) δ) :
    e ≤ Real.sqrt (e/δ) ∧ Real.sqrt (e/δ) ≤ 1 := by
  have h₁ := he.1.trans_le he.2
  have h₂ := he.2.trans hd.2
  exact ⟨Real.le_sqrt_of_sq_le ((by nlinarith [he.1] : e^2 ≤ e).trans (le_div_self he.1.le h₁ hd.2)),
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact (div_le_one h₁).mpr he.2⟩⟩

/-- Constant for a fixed pair of geometric rates. -/
def comparisonCost (C A B D q θ : ℝ) :=
  (D+3*Real.pi*B)*(1-q)⁻¹+(2*C*(1+2*C)+B*(1-q)⁻¹)*A*(1-θ)⁻¹+4*C^2*Real.pi

/-- Uniform endpoint comparison from the local flight estimates. -/
theorem comparison {D L : ℝ} (h : Kernels z δ e C m ψ κ)
    (hd : δ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C)
    (ha : ‖a‖ ≤ e) (he : e ∈ Ioc (0:ℝ) δ) (hk : ContDiff ℝ 1 κ)
    (hq : q ∈ Ico (0:ℝ) 1) (ht : θ ∈ Ico (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ n, Measurable (χ n)) (hr : ∀ n p, χ n p ∈ Icc (0:ℝ) 1)
    (hl : ∀ n, (diskLabels z δ).real {p | χ n p ≠ 1} ≤ A*Real.sqrt (e/δ)*θ^n)
    (hb : ∀ n, Measurable (b n)) (hs : ∀ n p, |b n p| ≤ B*Real.sqrt (e/δ)*q^n)
    (g : ℕ → Label → ℝ → ℝ) (gm : ∀ n, Measurable (Function.uncurry (g n)))
    (hg : ∀ n u s, |g n u s| ≤ 1) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hstep : ∀ n, |localTerm (diskLabels z δ) (χ n) (iterate χ b δ z a m κ n)
      (g n) (g (n+1))| ≤ D*L*Real.sqrt (e/δ)*q^n)
    (hn : ∃ n, read (diskLabels z δ) (iterate χ b δ z a m κ n) (g n) = 0) :
    |sliceRead m κ (g 0) 1 - sliceRead m κ (g 0) 0| ≤
      comparisonCost C A B D q θ * L * Real.sqrt (e/δ) := by
  have := label_finite z hd.1
  have he' := he.2.trans hd.2
  have hi (n) := cost_integrable (z := z) h.clock hd.1 (hb n) (hs n)
  have hj := iterate_integrable h hd.1 hc ha he' hk hf hr hi
  have H := evolution h hd.1 hc ha he' hk hq ht hA hB hf hr hl hb hs
  have hL' := zero_le_one.trans hL
  have h₁ := H.compare hj hi hf g gm hg (mul_nonneg hD hL') hstep hn
  rw [Measure.real,label_mass _ hd.1,ENNReal.toReal_ofReal (by positivity)] at h₁
  obtain ⟨h₂,h₃⟩ := root_scale hd he
  have h₄ := sub_pos.mpr hq.2
  have h₅ := sub_pos.mpr ht.2
  have hs' := Real.sqrt_nonneg (e/δ)
  let r := Real.sqrt (e/δ)
  let W := 3*Real.pi*B*(1-q)⁻¹+(2*C*(1+2*C)+B*(1-q)⁻¹)*A*(1-θ)⁻¹+4*C^2*Real.pi
  have hw : 0 ≤ W := by unfold W; positivity
  apply (seed_error h hd.1 hc ha he' hk (gm 0) (hg 0)).trans
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*C^2*Real.pi))).trans
  refine le_trans (b := (D*L*(1-q)⁻¹+W)*r) ?_ ?_
  · have hy := mul_le_mul_of_nonneg_left h₃ hB
    have hz := mul_le_mul_of_nonneg_right hy
      (by positivity : 0 ≤ (1-q)⁻¹*A*(1-θ)⁻¹*r)
    unfold W r at *
    linarith only [hz]
  · apply mul_le_mul_of_nonneg_right _ hs'
    refine (add_le_add le_rfl (le_mul_of_one_le_right hw hL)).trans_eq ?_
    unfold W comparisonCost
    ring

end Flows.Billiards3D.Front.Rotation.Transport
