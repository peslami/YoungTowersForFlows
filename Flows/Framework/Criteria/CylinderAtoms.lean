module

public import Flows.Framework.Criteria.CylinderAtom

/-! # Uniform estimates for all comparable subcylinders -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Cylinders.Comparable
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {d : X → X → ℝ} {width : List ι → ℝ} {η C c lam L κ a : ℝ} {m : Measure Y}
variable (h : Comparable T m d width lam κ η C c)
include h

/-- Uniform measures on inverse images.
Choose both constants before specifying either cylinder or
the scale. The anchor varies over the whole parent cylinder. -/
theorem atoms (hm : m univ = 1) (hL : 1 ≤ L) {S : Set (X × X)}
    (hS : MeasurableSet S) (hp : 0 < (T.ν.prod T.ν) S)
    (ha : 0 < a) (hd : ∀ p ∈ S, a ≤ d p.1 p.2) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ w, r ≤ width w →
      ∀ v, wordStrip T.F T.A v ⊆ wordStrip T.F T.A w →
      r ≤ width v → width v ≤ L*r →
      ∃ τ, Atom T m width r η (C*L) c' K w v τ := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨K,hK,hcmp⟩ := T.word_comparison
  let c' := min (c*c*a) (c * ((T.ν.prod T.ν) S).toReal)
  have hm' := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hc := h.positive
  have hc' : 0 < c' := lt_min (by positivity) (mul_pos hc hm')
  refine ⟨c',K,hc',zero_lt_one.trans_le hK,fun r hr w hw v hv hv₀ hv₁ => ?_⟩
  let b : Ici (1 : ℝ) := ⟨width w / r,(one_le_div hr).mpr hw⟩
  have hf := paired_measurable T v b
  let τ := (T.ν.prod T.ν).map (paired T v b)
  have hfac : ∀ᵐ p ∂τ, (p.2.2 : ℝ) = width w / r :=
    (ae_map_iff hf.aemeasurable
      (measurableSet_eq_fun (measurable_subtype_coe.comp measurable_snd.snd)
        measurable_const)).mpr (Eventually.of_forall fun _ => rfl)
  refine ⟨τ,?_,hfac,?_,?_,h.atom_lower hm hS ha hd hr hv₀ b
    (min_le_left _ _) (min_le_right _ _),?_⟩
  · unfold τ
    rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,
      ← univ_prod_univ,Measure.prod_prod,T.mass,one_mul]
  · intro A hA
    have he : paired T v b ⁻¹' {p | p.1 ∈ A} =
        (T.B.back v ⁻¹' A) ×ˢ (univ : Set X) := by
      ext x
      exact ⟨fun hx => ⟨hx,trivial⟩,fun hx => hx.1⟩
    unfold τ
    rw [Measure.map_apply hf (show MeasurableSet {p : Triple X | p.1 ∈ A} from measurable_fst hA),he,Measure.prod_prod,T.mass,mul_one,mul_comm]
    exact ((hcmp v).2 A hA).2
  · intro A hA
    have he : paired T v b ⁻¹' {p | p.2.1 ∈ A} =
        (univ : Set X) ×ˢ (T.B.back v ⁻¹' A) := by
      ext x
      exact ⟨fun hx => ⟨trivial,hx⟩,fun hx => hx.2⟩
    unfold τ
    rw [Measure.map_apply hf (show MeasurableSet {p : Triple X | p.2.1 ∈ A} from measurable_snd.fst hA),he,Measure.prod_prod,T.mass,one_mul,mul_comm]
    exact ((hcmp v).2 A hA).2
  · intro z hz
    have hin : ∀ᵐ p ∂τ, p.1 ∈ wordStrip T.F T.A v ∧ p.2.1 ∈ wordStrip T.F T.A v :=
      (ae_map_iff hf.aemeasurable ((measurable_fst (T.strips.word_set v)).inter
        (measurable_snd.fst (T.strips.word_set v)))).mpr
          (Eventually.of_forall fun x =>
            ⟨T.strips.word_inside v x.1,T.strips.word_inside v x.2⟩)
    filter_upwards [hin,hfac] with p hp' hb
    intro y u
    have hn := Real.rpow_nonneg (dist_nonneg (x := y) (y := u)) η
    constructor
    · refine (h.size z p.1 y u).trans (mul_le_mul_of_nonneg_right ?_ hn)
      rw [hb,mul_assoc _ r, mul_div_cancel₀ _ hr.ne']
      exact mul_le_mul (le_mul_of_one_le_right h.constant.le hL)
        (h.cylinder_distance w hz (hv hp'.1)) (by
          by_cases he : z = p.1
          · rw [he,h.zero]
          exact (h.separates _ _ he).le) (mul_nonneg h.constant.le (zero_le_one.trans hL))
    · refine (h.size p.1 p.2.1 y u).trans (mul_le_mul_of_nonneg_right ?_ hn)
      rw [mul_assoc C L r]
      exact mul_le_mul_of_nonneg_left ((h.cylinder_distance v hp'.1 hp'.2).trans hv₁)
        h.constant.le

end
end Flows.Framework.Cylinders.Comparable
