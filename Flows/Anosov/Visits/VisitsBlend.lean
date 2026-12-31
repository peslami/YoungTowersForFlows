module

public import Flows.Anosov.Visits.VisitsGeometricArcs

/-! # Normalized combinations of measures on short unstable arcs -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

open Set Real MeasureTheory
open scoped ENNReal
variable {M : Type} [MeasurableSpace M] {S : Measure M → Prop} {ξ : Measure M}

/-- Finite convex combination.
The coefficients of the local arc measures sum to one. -/
def Blend (S : Measure M → Prop) (ξ : Measure M) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ≥0∞) (ν : Fin n → Measure M),
    ∑ i, w i = 1 ∧ (∀ i, S (ν i)) ∧ ξ = Measure.sum (fun i => w i • ν i)

/-- Total mass.
Normalization on each piece gives mass one on the full arc. -/
theorem Blend.mass (h : Blend S ξ) (hm : ∀ ν, S ν → ν univ = 1) : ξ univ = 1 := by
  obtain ⟨n,w,ν,hw,hν,rfl⟩ := h
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  exact (Finset.sum_congr rfl (fun i _ => by
    rw [smul_apply,smul_eq_mul,hm _ (hν i),mul_one])).trans hw

/-- Common upper bound.
The number of pieces does not enter the integral bound. -/
theorem Blend.integral_le (h : Blend S ξ) {f : M → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ ν, S ν → (∫⁻ x, f x ∂ν) ≤ C) : (∫⁻ x, f x ∂ξ) ≤ C := by
  obtain ⟨n,w,ν,hw,hν,rfl⟩ := h
  rw [lintegral_sum_measure,tsum_fintype]
  calc
    _ ≤ ∑ i, w i * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_smul_measure,smul_eq_mul]
      exact mul_le_mul_right (hf _ (hν i)) _
    _ = C := by rw [← Finset.sum_mul,hw,one_mul]

/-- Exceptional sets.
A property holding almost everywhere on each piece persists on the arc. -/
theorem Blend.ae (h : Blend S ξ) {p : M → Prop}
    (hp : ∀ ν, S ν → ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂ξ, p x := by
  obtain ⟨n,w,ν,_,hν,rfl⟩ := h
  exact Measure.ae_sum_iff.mpr fun i => Measure.ae_smul_measure (hp _ (hν i)) _

open Passage (Reference Volume)
variable [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {V : Volume M}
    {v : Reference A V} {δ ρ D d E m : ℝ}

/-- Jacobian powers on the full unstable arc.
The same exponent and constants work for both permitted signs and for
the improper integral on every normalized combination of the pieces. -/
theorem Blend.jacobian (h : Blend S ξ)
    (hj : ∀ ν, S ν →
      (∀ a : Bool, a = true ∨ m = 0 → ∀ t : ℝ, 0 ≤ t →
        (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
          ∂ν) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
      (∫⁻ x, (improper A (signed (divergence v) δ true) x)^ρ ∂ν) ≤ ENNReal.ofReal E ∧
      ∀ᵐ x ∂ν, improper A (signed (divergence v) δ true) x < ∞) :
    (∀ a : Bool, a = true ∨ m = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
        ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
    (∫⁻ x, (improper A (signed (divergence v) δ true) x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
    ∀ᵐ x ∂ξ, improper A (signed (divergence v) δ true) x < ∞ := by
  exact ⟨fun a ha t ht => h.integral_le (fun ν hν => (hj ν hν).1 a ha t ht),
    h.integral_le (fun ν hν => (hj ν hν).2.1),h.ae (fun ν hν => (hj ν hν).2.2)⟩

end Flows.Anosov.Visits
