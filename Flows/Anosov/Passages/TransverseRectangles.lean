module

public import Flows.Anosov.Equilibrium.Variational
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Masses of transverse rectangles -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J D Q R : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ}

/-- Transverse density.
Represent the transverse measure on rectangles relative to two finite coordinate measures. -/
structure Density (m : Measure (ℝ × ℝ)) (ν σ : Measure ℝ) (I J : Set ℝ)
    (H : ℝ × ℝ → ℝ) (c C : ℝ) : Prop where
  lower : 0 < c
  upper : 0 < C
  bounds : ∀ z ∈ I ×ˢ J, c ≤ H z ∧ H z ≤ C
  integrable : IntegrableOn H (I ×ˢ J) (ν.prod σ)
  measure : ∀ D ⊆ I, ∀ R ⊆ J, MeasurableSet D → MeasurableSet R →
    m.real (D ×ˢ R) = ∫ z in D ×ˢ R, H z ∂ν.prod σ

section
open Density
variable [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Iterated integral.
At fixed first label integrate in the second coordinate and then integrate in the first. -/
theorem Density.iterated (h : Density m ν σ I J H c C) (hd : D ⊆ I) (hr : R ⊆ J)
    (hD : MeasurableSet D) (hR : MeasurableSet R) :
    m.real (D ×ˢ R) = ∫ x in D, ∫ y in R, H (x,y) ∂σ ∂ν :=
  (h.measure D hd R hr hD hR).trans (setIntegral_prod _ (h.integrable.mono_set (prod_mono hd hr)))

/-- Two-sided comparison.
Use both bounds for the density throughout the given rectangle. -/
theorem Density.rectangle (h : Density m ν σ I J H c C) (hd : D ⊆ I) (hr : R ⊆ J)
    (hD : MeasurableSet D) (hR : MeasurableSet R) :
    c * (ν.real D * σ.real R) ≤ m.real (D ×ˢ R) ∧
    m.real (D ×ˢ R) ≤ C * (ν.real D * σ.real R) := by
  have hm := hD.prod hR
  have hs : D ×ˢ R ⊆ I ×ˢ J := prod_mono hd hr
  have ht := h.integrable.mono_set hs
  rw [h.measure D hd R hr hD hR,← measureReal_prod_prod]
  constructor
  · exact setIntegral_ge_of_const_le_real hm (measure_ne_top _ _)
      (fun z hz => (h.bounds z (hs hz)).1) ht
  have hl := setIntegral_mono_on ht (integrableOn_const (measure_ne_top _ _)) hm
    (fun z hz => (h.bounds z (hs hz)).2)
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at hl

/-- Relative mass of a subrectangle.
Divide the bounds at a common second interval to cancel its mass. -/
theorem Density.relative (h : Density m ν σ I J H c C)
    (hd : D ⊆ I) (hq : Q ⊆ I) (hr : R ⊆ J)
    (hD : MeasurableSet D) (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hs : 0 < σ.real R) :
    0 < m.real (Q ×ˢ R) ∧
    c/C * (ν.real D/ν.real Q) ≤ m.real (D ×ˢ R)/m.real (Q ×ˢ R) ∧
    m.real (D ×ˢ R)/m.real (Q ×ˢ R) ≤ C/c * (ν.real D/ν.real Q) := by
  obtain ⟨ha,hb⟩ := h.rectangle hd hr hD hR
  obtain ⟨he,hf⟩ := h.rectangle hq hr hQ hR
  have hc := h.lower
  have hC := h.upper
  have hm := (mul_pos hc (mul_pos hp hs)).trans_le he
  refine ⟨hm,?_,?_⟩
  · apply le_trans _ (div_le_div₀ measureReal_nonneg ha hm hf)
    exact le_of_eq (by field_simp)
  apply le_trans (div_le_div₀ (by positivity) hb (by positivity) he)
  exact le_of_eq (by field_simp)

end
end Flows.Anosov.Transverse
