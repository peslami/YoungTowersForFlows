import Flows.Billiards3D.Collision.CollisionMixture
import Flows.Billiards3D.Collision.CollisionRecovery
import Flows.Billiards3D.Collision.CollisionMass

/-! # CollisionEstimates -/

open Billiard3D MeasureTheory Set
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- A cutoff between zero and one that vanishes off
the slab has integral bounded by the measure of that slab. -/
theorem integral_slab {ν : Measure (E3 × E3)} [IsFiniteMeasure ν] {s : ℝ}
    {f : E3 × E3 → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂ν, (0 ≤ f x ∧ f x ≤ 1) ∧ (x ∉ Slab T P s → f x = 0)) :
    ∫ x, f x ∂ν ≤ ν.real (Slab T P s) := by
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1 <|
    hb.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1.1]; exact hx.1.2
  have key := (integrable_const (μ := ν) (1 : ℝ)).indicator
    (slab_measurable (T := T) (P := P) (s := s))
  refine (integral_mono_ae hi key ?_).trans_eq ?_
  · filter_upwards [hb] with x hx
    by_cases h : x ∈ Slab T P s
    · rw [indicator_of_mem h]; exact hx.1.2
    · rw [indicator_of_notMem h, hx.2 h]
  · rw [integral_indicator slab_measurable, setIntegral_const, smul_eq_mul, mul_one]

/-- One class, prefactor and decay rate for Lemma 20.5.
The factor D in the support of the cutoff is fixed before the prefactor. -/
structure Estimates (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc : ℕ)
    (D C θ : ℝ) : Prop where
  source : Mixture T P w B Nc
  strip : ∀ ν ∈ T.cls P w B Nc 0, ∀ s : ℝ, 0 < s → ∀ f : E3 × E3 → ℝ,
    Measurable f → (∀ x ∈ T.Sigma P.sf, (0 ≤ f x ∧ f x ≤ 1) ∧
      (x ∉ Slab T P (D * s) → f x = 0)) → ∫ x, f x ∂ν ≤ C * s
  decay : ∀ ν ∈ T.cls P w B Nc 0, ∀ (f : E3 × E3 → ℝ) (L : ℝ), SectionTest T P f L →
    ∀ n : ℕ, |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f x ∂(T.muFlat P.sf)| ≤ C * θ ^ n * L
  recover : ∀ ν ∈ T.cls P w B Nc 0, ∀ (g : E3 × E3 → ℝ) (H ε : ℝ),
    Measurable g → 1 ≤ H → 0 < ε → (∀ x ∈ T.Sigma P.sf, ε ≤ g x ∧ g x ≤ 1) →
    (∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ H * ‖x - y‖) →
    ∀ n : ℕ, C * (1 + Real.log H + Real.log ε⁻¹) ≤ n →
      Measure.map (T.Fb P.sf)^[n] (weighted ν g) ∈ T.cls P w B Nc 0

/-- Three estimates with a common constant for the fixed class. -/
theorem estimates (h : T.Setup P w k₀ C₀ B Nc) (ha : Small T P) {D : ℝ} (hd : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Estimates T P w B Nc D C θ := by
  obtain ⟨K, hK, hsl⟩ := slab_bound h.adm ha w B Nc
  obtain ⟨A, _, θ, hθ, hθ', hc⟩ := h.equi_holder (α := 1) zero_lt_one le_rfl
  obtain ⟨R, hR, hr⟩ := recovery h
  let C := max R (max A (K * D))
  have h₁ : R ≤ C := le_max_left _ _
  have h₂ : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : K * D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hR.trans h₁, θ, hθ, hθ', mixture h, ?_, ?_, ?_⟩
  · intro ν hν s hs f hf hb
    have := hν.1
    refine (integral_slab hf (hν.2.1.mono hb)).trans ?_
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsl ν hν _ (mul_pos hd hs))
    rw [ENNReal.toReal_ofReal (by have := zero_lt_one.trans_le hK; positivity), ← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right h₃ hs.le)
  · intro ν hν f L hf n
    have := hν.1
    obtain ⟨x, hx⟩ := hν.2.1.exists
    have hL := (abs_nonneg _).trans (hf.bound x hx)
    exact (equi_zero h hc hν hf n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hθ.le _)) hL)
  · intro ν hν g H ε hg hH he hb hl n hn
    have := hν.1
    obtain ⟨x, hx⟩ := hν.2.1.exists
    have he' := (hb x hx).1.trans (hb x hx).2
    have hlH := Real.log_nonneg hH
    have hle := Real.log_nonneg ((one_le_inv₀ he).mpr he')
    exact hr ν hν g H ε hg hH he hb hl n
      ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hn)

/-- Lemma 20.5 on the lifted section, conditional on qualitative
collision mixing. Choose the setup before fixing the support factor. -/
theorem exists_estimates (T : Table) (ht : T.FiniteHorizon) (hm : T.Mixing)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc ∧ Small T P ∧
      ∀ D > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Estimates T P w B Nc D C θ := by
  obtain ⟨P,w,k,C,B,N,e,h,ha⟩ := exists_small_setup T ht hm hγ hγ'
  exact ⟨P,w,k,C,B,N,e,h,ha,fun _ hd => estimates h ha hd⟩

end Flows.Billiards3D.Collision
