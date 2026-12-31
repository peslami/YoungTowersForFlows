module

public import Flows.Framework.Visits.WordFrequency

/-! # A fixed family of visit weights

Endpoint inequalities use the same family at all scales. Its members
are real functions for the orbit estimates and extended nonnegative
densities for integration.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable [MeasurableSpace X] {ν : Measure X}

/-- Family of visit weights. The parameter ranges
over a fixed interval with the origin excluded. -/
structure Family (F : X → X) (Z : Set X) (ν : Measure X) where
  C : ℝ
  c : ℝ
  δ : ℝ
  upper_pos : 0 < C
  decay_pos : 0 < c
  range_pos : 0 < δ
  w : Ioc (0 : ℝ) δ → X → ℝ
  measurable : ∀ ε, Measurable (w ε)
  lower : ∀ ε x, 1 ≤ w ε x
  integral : ∀ ε, (∫⁻ x, ENNReal.ofReal (w ε x) ∂ν) ≤ ENNReal.ofReal C
  bounds : ∀ ε, Bounds F Z ν C c ε.val (w ε)

/-- For Remark 3.3. Densities for the endpoint estimates. Use
the image of the entire allowed interval of parameters. -/
def Family.densities (H : Family F Z ν) : Set (X → ℝ≥0∞) :=
  range fun ε x => ENNReal.ofReal (H.w ε x)

/-- Uniform integral for densities. The same integral
bound holds for every member of the image. -/
theorem Family.density (H : Family F Z ν) {v : X → ℝ≥0∞} (hv : v ∈ H.densities) :
    Measurable v ∧ (∀ x, 1 ≤ v x) ∧ (∫⁻ x, v x ∂ν) ≤ ENNReal.ofReal H.C := by
  obtain ⟨ε,rfl⟩ := hv
  exact ⟨(H.measurable ε).ennreal_ofReal,fun x => ENNReal.one_le_ofReal.mpr (H.lower ε x),
    H.integral ε⟩

/-- Choice of one family. Resolve the existential
quantifiers in the weight condition once, before varying any scale. -/
theorem family_iff : Nonempty (Family F Z ν) ↔ Weights F Z ν := by
  constructor
  · rintro ⟨H⟩
    refine ⟨H.C,H.c,H.δ,H.upper_pos,H.decay_pos,H.range_pos,fun ε he hu => ?_⟩
    let a : Ioc (0 : ℝ) H.δ := ⟨ε,he,hu⟩
    exact ⟨H.w a,H.measurable a,H.lower a,H.integral a,H.bounds a⟩
  · rintro ⟨C,c,δ,hC,hc,hd,h⟩
    have hw (ε : Ioc (0 : ℝ) δ) := h ε ε.property.1 ε.property.2
    choose w hm hl hi hb using hw
    exact ⟨⟨C,c,δ,hC,hc,hd,w,hm,hl,hi,hb⟩⟩

/-- Every return counts. For the full future space
the constant weight one works with both constants equal to one. -/
noncomputable def fullFamily (F : X → X) (hν : ν univ = 1) : Family F univ ν where
  C := 1
  c := 1
  δ := 1
  upper_pos := one_pos
  decay_pos := one_pos
  range_pos := one_pos
  w _ _ := 1
  measurable _ := measurable_const
  lower _ _ := le_rfl
  integral _ := by simp [hν]
  bounds ε n _ := by
    have he := ε.property.1
    refine Eventually.of_forall fun x => ?_
    simp only [total,indicator_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,one_mul]
    exact ⟨Real.one_le_exp_iff.mpr (by positivity),
      by linarith [Real.add_one_le_exp (ε.val*(1-n))]⟩

end Flows.Framework.Visits
