module

public import Flows.Anosov.Passages.TransverseMarginals

/-! # Comparison of normalized marginal masses -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Transverse
variable {I J D Q R I' J' D' Q' R' : Set ℝ} {m m' : Measure (ℝ × ℝ)}
    {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ} {c C c' C' : ℝ}

section
open Density
variable [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν'] [IsFiniteMeasure σ']

/-- Ratio comparison.
Use the two density bounds with a common ratio of transverse masses. -/
theorem Density.change_ratio {a b u : ℝ} (hc : 0 < c) (hC : 0 < C) (hc' : 0 < c') (hC' : 0 < C')
    (h₁ : c/C*a ≤ u) (h₂ : u ≤ C/c*a) (h₃ : c'/C'*b ≤ u) (h₄ : u ≤ C'/c'*b) :
    (c/C)*(c'/C')*b ≤ a ∧ (c'/C')*(c/C)*a ≤ b := by
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h₃.trans h₂) (div_pos hc hC).le).trans_eq
      (by field_simp)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h₁.trans h₄) (div_pos hc' hC').le).trans_eq
    (by field_simp)

/-- Transport between two rectangles.
Preservation of the two transverse masses gives both marginal bounds. -/
theorem Density.transport (h : Density m ν σ I J H c C) (h' : Density m' ν' σ' I' J' H' c' C')
    (hd : D ⊆ I) (hq : Q ⊆ I) (hr : R ⊆ J)
    (hD : MeasurableSet D) (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hs : 0 < σ.real R)
    (hd' : D' ⊆ I') (hq' : Q' ⊆ I') (hr' : R' ⊆ J')
    (hD' : MeasurableSet D') (hQ' : MeasurableSet Q') (hR' : MeasurableSet R')
    (hp' : 0 < ν'.real Q') (hs' : 0 < σ'.real R')
    (ha : m.real (D ×ˢ R) = m'.real (D' ×ˢ R'))
    (hb : m.real (Q ×ˢ R) = m'.real (Q' ×ˢ R')) :
    (c/C)*(c'/C')*(ν'.real D'/ν'.real Q') ≤ ν.real D/ν.real Q ∧
    (c'/C')*(c/C)*(ν.real D/ν.real Q) ≤ ν'.real D'/ν'.real Q' := by
  obtain ⟨_,h₁,h₂⟩ := h.relative hd hq hr hD hQ hR hp hs
  obtain ⟨_,h₃,h₄⟩ := h'.relative hd' hq' hr' hD' hQ' hR' hp' hs'
  rw [ha,hb] at h₁ h₂
  exact change_ratio h.lower h.upper h'.lower h'.upper h₁ h₂ h₃ h₄

end
end Flows.Anosov.Transverse
