module

public import Flows.Anosov.Scales.VisitsDisplacement

/-! # Uniform mass from the circuit integral -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records

/-- Square threshold. The two constants are uniform in the scale, the
measure of mass one and the displacement function. -/
theorem mean_square {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∀ {X : Type} [MeasurableSpace X] (μ : Measure X), μ univ = 1 →
    ∀ (f : X → ℝ) (ρ : ℝ), 0 < ρ → Measurable f →
    (∀ᵐ x ∂μ, |f x| ≤ B*ρ) → a*ρ^2 ≤ (∫ x, (f x)^2 ∂μ) →
    ENNReal.ofReal c ≤ μ {x | c*ρ ≤ |f x| ∧ |f x| ≤ B*ρ} := by
  let c := min (sqrt (a/2)) (a/(2*B^2))
  refine ⟨c,by unfold c; positivity,?_⟩
  intro X _ μ hm f ρ hr hf hb hs
  have : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  let E := {x | c*ρ ≤ |f x| ∧ |f x| ≤ B*ρ}
  have he : MeasurableSet E :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hf)).inter (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
  have hi := (integrable_const (μ := μ) ((B*ρ)^2)).indicator he
  have hu : a*ρ^2 ≤ ∫ x, a/2*ρ^2 + E.indicator (fun _ => (B*ρ)^2) x ∂μ := by
    refine hs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_const _).add hi) ?_)
    filter_upwards [hb] with x hx
    change (f x)^2 ≤ a/2*ρ^2 + E.indicator (fun _ => (B*ρ)^2) x
    by_cases h : c*ρ ≤ |f x|
    · rw [indicator_of_mem (show x ∈ E from ⟨h,hx⟩)]
      exact (sq_le_sq.mpr (hx.trans (le_abs_self _))).trans
        (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem (show x ∉ E from fun hy => h hy.1),add_zero]
    have h' := (le_of_not_ge h).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
    have hh := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rwa [sq_abs,mul_pow,sq_sqrt (by positivity)] at hh
  rw [integral_add (integrable_const _) hi,integral_const,Measure.real_def,hm,
    ENNReal.toReal_one,one_smul,integral_indicator he,setIntegral_const,smul_eq_mul] at hu
  change ENNReal.ofReal c ≤ μ E
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ E),
    ENNReal.toReal_ofReal (by unfold c; positivity)]
  refine le_trans (min_le_right _ _) ((div_le_iff₀ (by positivity : 0 < 2*B^2)).mpr ?_)
  change a ≤ μ.real E * (2*B^2)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith

/-- Uniform lower mass from the circuit square.
A positive integral of the square ensures its integrability.
Use a measurable version of the absolute value in the framework
estimate, then return to the original displacement. -/
theorem square_mass {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∀ {X : Type} [MeasurableSpace X] (μ : Measure X), μ univ = 1 →
    ∀ (f : X → ℝ) (d : ℝ), 0 < d →
    (∀ᵐ x ∂μ, |f x| ≤ B*d) → a*d^2 ≤ (∫ x, f x ^ 2 ∂μ) →
    ENNReal.ofReal c ≤ μ {x | c*d ≤ |f x| ∧ |f x| ≤ B*d} := by
  obtain ⟨c,hc,h⟩ := mean_square ha hB
  refine ⟨c,hc,?_⟩
  intro X _ μ hm f d hd hb hs
  have hi : Integrable (fun x => f x ^ 2) μ := by
    by_contra hn
    rw [integral_undef hn] at hs
    exact (not_le_of_gt (by positivity)) hs
  let g := hi.aestronglyMeasurable.aemeasurable.mk (fun x => f x ^ 2)
  have hg : Measurable g := hi.aestronglyMeasurable.aemeasurable.measurable_mk
  have he : ∀ᵐ x ∂μ, |√(g x)| = |f x| := by
    filter_upwards [hi.aestronglyMeasurable.aemeasurable.ae_eq_mk] with x hx
    change f x ^ 2 = g x at hx
    rw [← hx,sqrt_sq_eq_abs,abs_abs]
  have hw : (∫ x, f x ^ 2 ∂μ) = ∫ x, (√(g x)) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    exact (sq_abs _).symm.trans ((congrArg (· ^ 2) hx.symm).trans (sq_abs _))
  have hh := h μ hm (fun x => √(g x)) d hd hg.sqrt
    (by filter_upwards [he,hb] with x hx h'; exact hx.trans_le h') (hs.trans_eq hw)
  apply hh.trans_eq
  apply measure_congr
  filter_upwards [he] with x hx
  simp only [hx]

/-- The displacement window at all required scales.
The same constants apply for every starting label outside the
exceptional set at the chosen scale. -/
theorem Displacements.bands {τ : ℝ → ℝ → ℝ → ℝ → ℝ} {I Jplus Z : Set ℝ}
    {ν σ : Measure ℝ} {w : ℝ → ℝ → ℝ}
    (h : Displacements τ I Jplus Z ν σ w) (hσ : σ univ = 1) :
    ∃ η κ ε₀ d₀ c C b : ℝ, 0 < η ∧ 0 < κ ∧ 0 < ε₀ ∧ 0 < d₀ ∧ 0 < c ∧ 0 < C ∧ 0 < b ∧
    ∀ d ∈ Ioc (0:ℝ) d₀, (∃ n : ℕ, d = (1/2 : ℝ)^n) →
      ∃ S, AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S ∧
        ∀ᵐ u ∂ν.restrict Z,
          ENNReal.ofReal b ≤ ((S u).prod (σ.prod σ))
            {p | b*d ≤ |τ p.1.1 p.1.2.1 p.2.1 p.2.2| ∧
              |τ p.1.1 p.1.2.1 p.2.1 p.2.2| ≤ C*d} := by
  obtain ⟨η,κ,ε₀,d₀,c,C,hη,hκ,hε,h₀,hc,hC,g⟩ := h
  obtain ⟨b,hb,h'⟩ := square_mass hc hC
  refine ⟨η,κ,ε₀,d₀,c,C,b,hη,hκ,hε,h₀,hc,hC,hb,?_⟩
  intro d hd hh
  obtain ⟨S,hS⟩ := g d hd hh
  refine ⟨S,hS,?_⟩
  have : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.one_lt_top⟩
  filter_upwards [hS.triples,hS.circuit] with u hu hf
  have : IsFiniteMeasure (S u) := ⟨hu.1.trans_lt ENNReal.one_lt_top⟩
  have hm : (S u).prod (σ.prod σ) univ = 1 := by
    rw [← univ_prod_univ,Measure.prod_prod,hu.1,one_mul,← univ_prod_univ,
      Measure.prod_prod,hσ,one_mul]
  exact h' _ hm (fun p => τ p.1.1 p.1.2.1 p.2.1 p.2.2) d hd.1 hf.1 hf.2

end Flows.Anosov.Visits
