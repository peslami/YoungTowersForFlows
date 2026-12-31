module

public import Flows.Anosov.Visits.VisitsComparisons

/-! # Unnormalized product inequalities -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow
variable (ν σ τ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-- Weighted estimate.
Remove the three masses and treat zero product measure separately. -/
theorem weighted_divide {K : ℝ} (hk : 0 < K) :
    let L := (ν.prod σ).prod τ
    ∃ R : ℝ, 0 < R ∧ ∀ P Q U V : Coordinates → ℝ,
      Integrable P L → Integrable Q L → Integrable (fun z => U z * V z) L →
      (∀ z, 0 ≤ U z) → (∀ z, 0 ≤ V z) →
      (∀ᵐ z ∂L,
        (∀ᵐ x ∂ν, ∀ᵐ t ∂τ, U z ≤ K * P ((x,z.1.2),t)) ∧
        (∀ᵐ y ∂σ, ∀ᵐ t ∂τ, V z ≤ K * Q ((z.1.1,y),t))) →
      (∫ z, U z * V z ∂L) ≤ R * (∫ z, P z ∂L) * ∫ z, Q z ∂L := by
  dsimp only
  by_cases hz : (ν.prod σ).prod τ = 0
  · exact ⟨1,one_pos,fun P Q U V _ _ _ _ _ _ => by simp [hz]⟩
  have : NeZero ν := ⟨by intro he; simp [he] at hz⟩
  have : NeZero σ := ⟨by intro he; simp [he] at hz⟩
  have : NeZero τ := ⟨by intro he; simp [he] at hz⟩
  let d := (ν.real univ * τ.real univ) * (σ.real univ * τ.real univ)
  have hd : 0 < d := mul_pos (mul_pos measureReal_univ_pos measureReal_univ_pos)
    (mul_pos measureReal_univ_pos measureReal_univ_pos)
  refine ⟨K^2 * τ.real univ / d,div_pos (mul_pos (sq_pos_of_pos hk) measureReal_univ_pos) hd,?_⟩
  intro P Q U V hp hq hpq hp' hq' h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
  exact weighted_product hp hq hpq hp' hq' h

/-- Unweighted estimate.
Apply the same estimate without changing the factors. -/
theorem divide {K : ℝ} (hk : 0 < K) :
    let L := (ν.prod σ).prod τ
    ∃ R : ℝ, 0 < R ∧ ∀ P Q : Coordinates → ℝ,
      Integrable P L → Integrable Q L → Integrable (fun z => P z * Q z) L →
      (∀ z, 0 ≤ P z) → (∀ z, 0 ≤ Q z) →
      (∀ᵐ z ∂L,
        (∀ᵐ x ∂ν, ∀ᵐ t ∂τ, P z ≤ K * P ((x,z.1.2),t)) ∧
        (∀ᵐ y ∂σ, ∀ᵐ t ∂τ, Q z ≤ K * Q ((z.1.1,y),t))) →
      (∫ z, P z * Q z ∂L) ≤ R * (∫ z, P z ∂L) * ∫ z, Q z ∂L := by
  obtain ⟨R,hr,h⟩ := weighted_divide ν σ τ hk
  exact ⟨R,hr,fun P Q => h P Q P Q⟩

end Flows.Anosov.Visits
