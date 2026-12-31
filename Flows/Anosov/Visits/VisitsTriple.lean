module

public import Flows.Anosov.Visits.VisitsLinks

/-! # Integration along complementary coordinates -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Measure
variable {ν σ τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {P Q : Coordinates → ℝ} {K : ℝ}

/-- Slice bound.
Integrate a pointwise comparison over a slice. -/
theorem slice_le {f : ℝ → ℝ → ℝ} {a : ℝ}
    (hf : Integrable (fun x => ∫ t, f x t ∂τ) ν) (ht : ∀ᵐ x ∂ν, Integrable (f x) τ)
    (h : ∀ᵐ x ∂ν, ∀ᵐ t ∂τ, a ≤ K * f x t) :
    ν.real univ * τ.real univ * a ≤ K * ∫ x, ∫ t, f x t ∂τ ∂ν := by
  rw [mul_assoc,← integral_const_mul]
  suffices (∫ _ : ℝ, τ.real univ * a ∂ν) ≤ ∫ x, K * (∫ t, f x t ∂τ) ∂ν by
    simpa [integral_const,smul_eq_mul] using this
  apply integral_mono_ae (integrable_const _) (hf.const_mul _)
  filter_upwards [ht,h] with x hx hh
  simpa [integral_const,smul_eq_mul,integral_const_mul] using
    (integral_mono_ae (integrable_const a) (hx.const_mul K) hh)

/-- Weighted product bound.
Average over complementary labels and time before multiplying the resulting integral bounds. -/
theorem weighted_product {R S : Coordinates → ℝ}
    (hp : Integrable P ((ν.prod σ).prod τ)) (hq : Integrable Q ((ν.prod σ).prod τ))
    (hpq : Integrable (fun z => R z * S z) ((ν.prod σ).prod τ))
    (hp' : ∀ z, 0 ≤ R z) (hq' : ∀ z, 0 ≤ S z)
    (h : ∀ᵐ z ∂(ν.prod σ).prod τ,
      (∀ᵐ x ∂ν, ∀ᵐ t ∂τ, R z ≤ K * P ((x,z.1.2),t)) ∧
      (∀ᵐ y ∂σ, ∀ᵐ t ∂τ, S z ≤ K * Q ((z.1.1,y),t))) :
    (ν.real univ * τ.real univ) * (σ.real univ * τ.real univ) *
        (∫ z, R z * S z ∂(ν.prod σ).prod τ) ≤
      K^2 * τ.real univ * (∫ z, P z ∂(ν.prod σ).prod τ) *
        (∫ z, Q z ∂(ν.prod σ).prod τ) := by
  let p (y : ℝ) := ∫ x, ∫ t, P ((x,y),t) ∂τ ∂ν
  let q (x : ℝ) := ∫ y, ∫ t, Q ((x,y),t) ∂τ ∂σ
  have hip : Integrable p σ := hp.integral_prod_left.integral_prod_right
  have hiq : Integrable q ν := hq.integral_prod_left.integral_prod_left
  have h₁ : ∀ᵐ y ∂σ, ∀ᵐ x ∂ν, Integrable (fun t => P ((x,y),t)) τ :=
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp.prod_right_ae)
  have h₂ : ∀ᵐ x ∂ν, ∀ᵐ y ∂σ, Integrable (fun t => Q ((x,y),t)) τ :=
    ae_ae_of_ae_prod hq.prod_right_ae
  have h₃ : ∀ᵐ z ∂(ν.prod σ).prod τ,
      (ν.real univ * τ.real univ) * (σ.real univ * τ.real univ) * (R z * S z) ≤
        K^2 * (q z.1.1 * p z.1.2) := by
    filter_upwards [h,quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_snd.ae h₁),
      quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae h₂),
      quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_snd.ae hp.integral_prod_left.prod_left_ae),
      quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae hq.integral_prod_left.prod_right_ae)]
      with z hz hy hx hy' hx'
    have hy'' := slice_le hy' hy hz.1
    have hx'' := slice_le hx' hx hz.2
    have hn : 0 ≤ ν.real univ * τ.real univ * R z :=
      mul_nonneg (by positivity) (hp' z)
    have hn' : 0 ≤ σ.real univ * τ.real univ * S z :=
      mul_nonneg (by positivity) (hq' z)
    convert mul_le_mul hy'' hx'' hn' (hn.trans hy'') using 1
    · ring
    change K^2 * (q z.1.1 * p z.1.2) = K * p z.1.2 * (K * q z.1.1)
    ring
  have hi := integral_mono_ae (hpq.const_mul _) (((hiq.mul_prod hip).comp_fst τ).const_mul _) h₃
  rw [integral_const_mul,integral_const_mul,integral_fun_fst (fun z : ℝ × ℝ => q z.1 * p z.2),integral_prod_mul q p,smul_eq_mul] at hi
  rw [integral_prod P hp,integral_prod Q hq,integral_prod_symm _ hp.integral_prod_left,
    integral_prod _ hq.integral_prod_left]
  exact hi.trans_eq (by unfold p q; ring)

/-- Product integral.
Apply the weighted estimate to the same two factors. -/
theorem product_integral
    (hp : Integrable P ((ν.prod σ).prod τ)) (hq : Integrable Q ((ν.prod σ).prod τ))
    (hpq : Integrable (fun z => P z * Q z) ((ν.prod σ).prod τ))
    (hp' : ∀ z, 0 ≤ P z) (hq' : ∀ z, 0 ≤ Q z)
    (h : ∀ᵐ z ∂(ν.prod σ).prod τ,
      (∀ᵐ x ∂ν, ∀ᵐ t ∂τ, P z ≤ K * P ((x,z.1.2),t)) ∧
      (∀ᵐ y ∂σ, ∀ᵐ t ∂τ, Q z ≤ K * Q ((z.1.1,y),t))) :
    (ν.real univ * τ.real univ) * (σ.real univ * τ.real univ) *
        (∫ z, P z * Q z ∂(ν.prod σ).prod τ) ≤
      K^2 * τ.real univ * (∫ z, P z ∂(ν.prod σ).prod τ) *
        (∫ z, Q z ∂(ν.prod σ).prod τ) :=
  weighted_product hp hq hpq hp' hq' h


end Flows.Anosov.Visits
