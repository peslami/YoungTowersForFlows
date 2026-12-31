module

public import Flows.Anosov.Visits.VisitsDivergence

/-! # Jacobian estimates for short unstable arcs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse Passage
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    {c C α δ : ℝ} {z : ℝ × ℝ} {r L : ℝ} {V : Volume M}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure μ]

/-- Joint signed bounds.
Choose one fractional power for the ambient measure and the short arcs and bound the improper integral. -/
theorem jacobian_bounds (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hb : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (h : InBox μ b m) (hd : Density m ν σ R.I R.J H c C)
    (N : Heights.Neighborhood A b z r) (hl : 0 < L)
    (v : Reference A V) (hv : ∀ x, DifferentiableAt ℝ (fun t => log (v.jac t x)) 0)
    (ha : 0 < α) (hF : Framework.HolderControl (divergence v) α B)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) :
    ∃ ρ D d E : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ ∀ ξ,
      Family μ R N ν σ c L ξ →
      (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
        (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
          ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
      (∫⁻ x, (improper A (signed (divergence v) δ true) x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
      ∀ᵐ x ∂ξ, improper A (signed (divergence v) δ true) x < ∞ := by
  have : CompactSpace M := A.compact
  have hf := hF.continuous ha
  have hi : Integrable (divergence v) μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ρ,D,d,hr,hD,hd',hh⟩ := simultaneous (m := ∫ x, divergence v x ∂μ)
    (F := divergence v) (δ := δ) (A := A) (P := Family μ R N ν σ c L)
    (fun a h₀ => family_decay ht he hμ hb R h hd N ha (signed_holder hF δ a)
      (signed_negative hμ hi hm a h₀) hl)
  let E := exp (ρ*(B+|δ|)) * (∑' n : ℕ, D*exp (-d*n))
  refine ⟨ρ,D,d,E,hr,hD,hd',?_⟩
  intro ξ hξ
  constructor
  · intro a h₀ t ht'
    refine le_trans ?_ (hh a h₀ ξ hξ t ht')
    apply lintegral_mono
    intro x
    dsimp only
    rw [signed_identity A hf (jac_exponential v hv hf t x)]
  have hu := signed_holder hF δ true
  have hi' := improper_integral A (hu.continuous ha) hu.bound hu.nonneg
    ⟨hr.1,hr.2.le⟩ hd' hD.le (fun n => hh true (Or.inl rfl) ξ hξ n (Nat.cast_nonneg _))
  exact ⟨hi',improper_finite A (hu.continuous ha) hr.1 hi'⟩


end Flows.Anosov.Visits
