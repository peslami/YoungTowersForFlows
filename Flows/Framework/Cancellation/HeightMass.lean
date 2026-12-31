module

public import Flows.Framework.Cancellation.PairLoss

/-! # Height integrals for translated remainder profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {m : Measure A} {μ ν : Measure E} {a K L : ℝ} {F : A → ℝ → ℝ} {U : E → ℝ → ℝ}

/-- Squared height integral.
Use a nonnegative integral to allow comparisons before
establishing square integrability on the entire product. -/
def heightMass (f : ℝ → ℝ) := ∫⁻ s, ENNReal.ofReal (f s ^ 2)

/-- Measurability of the height integral.
Integrate the jointly measurable square in height. -/
theorem measurable_heightMass (hf : Measurable (uncurry F)) :
    Measurable (fun p => heightMass (F p)) :=
  (hf.pow_const 2).ennreal_ofReal.lintegral_prod_right'

/-- Squared product norm.
Evaluate the nonnegative integral when the square is integrable. -/
theorem heightMass_integral (hf : Measurable (uncurry F))
    (hi : Integrable (fun p => uncurry F p ^ 2) (m.prod volume)) :
    (∫⁻ p, heightMass (F p) ∂m) = ENNReal.ofReal (productHeight m F ^ 2) := by
  rw [productHeight,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hf.pow_const 2).ennreal_ofReal.aemeasurable]
  rfl

/-- Product norm from a height integral bound.
A finite majorant gives both square integrability and the
corresponding bound on the norm. -/
theorem heightMass_bound (hf : Measurable (uncurry F)) (hl : 0 ≤ L)
    (h : (∫⁻ p, heightMass (F p) ∂m) ≤ ENNReal.ofReal (L^2)) :
    Integrable (fun p => uncurry F p ^ 2) (m.prod volume) ∧ productHeight m F ≤ L := by
  have hi : Integrable (fun p => uncurry F p ^ 2) (m.prod volume) := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
    rw [lintegral_prod _ (hf.pow_const 2).ennreal_ofReal.aemeasurable]
    exact h.trans_lt ENNReal.ofReal_lt_top
  rw [heightMass_integral hf hi,ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
  exact ⟨hi,le_of_sq_le_sq h hl⟩

/-- Translated mean of a dominated measure.
Each fixed endpoint has its own translation. Integration
in height removes these translations from the bound. -/
theorem heightMass_mean [IsFiniteMeasure ν] (hν : ν univ ≤ 1) (ha : 0 ≤ a)
    (hμ : μ ≤ ENNReal.ofReal a • ν) (hu : Measurable (uncurry U))
    (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K) {τ : E → ℝ} (ht : Measurable τ) :
    heightMass (fun s => ∫ z, U z (s+τ z) ∂μ) ≤
      ENNReal.ofReal (a^2) * ∫⁻ z, heightMass (U z) ∂ν := by
  let G := fun z s => U z (s+τ z)
  have hm : Measurable (uncurry G) := hu.comp
    (measurable_fst.prodMk (measurable_snd.add (ht.comp measurable_fst)))
  have hi := (HeightBound.product (m := ν) hm (fun z => (hb z).translated
    (a := -τ z) (Eventually.of_forall fun s => by simp [G])) hk).1
  obtain ⟨hj,he⟩ := dominated_height_square hν ha hμ hm hi
  have hw := ENNReal.ofReal_le_ofReal he
  rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _),ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable] at hw
  refine hw.trans_eq (congrArg (_ * ·) (lintegral_congr fun z => ?_))
  exact lintegral_add_right_eq_self (fun s => ENNReal.ofReal (U z s ^ 2)) (τ z)

/-- Integration of the relative bound.
After taking the square root the remainder retains its
full factor and endpoint domination contributes its square root. -/
theorem heightMass_bind {Z : Type*} [MeasurableSpace Z] {κ : A → Measure Z}
    {g : Z → E} [IsFiniteMeasure ν] (hκ : Measurable κ) (hg : Measurable g)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hn : (m.bind κ).map g ≤ ENNReal.ofReal L • ν)
    (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K)
    (hf : Measurable (uncurry F))
    (he : ∀ᵐ p ∂m, heightMass (F p) ≤
      ENNReal.ofReal (a^2) * ∫⁻ z, heightMass (U (g z)) ∂κ p) :
    Integrable (fun p => uncurry F p ^ 2) (m.prod volume) ∧
      productHeight m F ≤ a * Real.sqrt L * productHeight ν U := by
  have hm := measurable_heightMass hu
  have hi := (HeightBound.product (m := ν) hu hb hk).1
  have hp : 0 ≤ productHeight ν U := Real.sqrt_nonneg _
  apply heightMass_bound hf (by positivity)
  refine (lintegral_mono_ae he).trans ?_
  have hj : Measurable (fun z => heightMass (U (g z))) := hm.comp hg
  have ht : Measurable (fun p => ∫⁻ z, heightMass (U (g z)) ∂κ p) :=
    (Measure.measurable_lintegral hj).comp hκ
  rw [lintegral_const_mul _ ht,← Measure.lintegral_bind hκ.aemeasurable hj.aemeasurable]
  have hw := lintegral_mono' hn (le_refl (fun z => heightMass (U z)))
  rw [lintegral_map hm hg,lintegral_smul_measure,smul_eq_mul,heightMass_integral hu hi] at hw
  refine (mul_le_mul_right hw _).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hl,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]

end
end Flows.Framework
