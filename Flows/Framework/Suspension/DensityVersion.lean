module

public import Flows.Framework.Suspension.MeasurableVersion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Versions of densities with fixed marginals

Replace exceptional past sections by the constant one. Extend the
remaining sections in the future coordinate. Full support and dominated
convergence then recover the past integral at every fixed future.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Classical
namespace Flows.Framework.Representative
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y]
    {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {ρ : Measure Y} [IsFiniteMeasure ρ] {H : X → Y → ℝ} {A α L : ℝ}

/-- Admissible section. Hold the past fixed in
the integral over futures and in the bound on pairs of futures. -/
def Section (ν : Measure X) (A α L : ℝ) (u : X → ℝ) : Prop :=
  (∀ᵐ x ∂ν, u x ∈ Icc L⁻¹ L) ∧ (∫ x, u x ∂ν) = 1 ∧
    ∀ᵐ p ∂ν.prod ν, dist (u p.1) (u p.2) ≤ A * dist p.1 p.2 ^ α

omit [BorelSpace X] [SecondCountableTopology X] [ν.IsOpenPosMeasure] [IsFiniteMeasure ν] in
/-- Constant section. The replacement respects both
the bounds and the prescribed integral. -/
theorem one_section (hν : ν univ = 1) (hL : 1 ≤ L) (hA : 0 ≤ A) :
    Section ν A α L (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => ⟨inv_le_one_of_one_le₀ hL,hL⟩,?_,?_⟩
  · simp [Measure.real,hν]
  · exact Eventually.of_forall fun p => by
      rw [dist_self]
      exact mul_nonneg hA (Real.rpow_nonneg dist_nonneg _)

omit [BorelSpace X] [SecondCountableTopology X] [ν.IsOpenPosMeasure] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] in
/-- Repair of exceptional pasts. Cover the exceptional
set by a measurable null set before modifying the joint function. -/
theorem repair (hν : ν univ = 1) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hm : Measurable (uncurry H))
    (hs : ∀ᵐ y ∂ρ, Section ν A α L (fun x => H x y)) :
    ∃ f : Y → X → ℝ, Measurable (uncurry f) ∧
      (∀ y, Section ν A α L (f y)) ∧ ∀ᵐ y ∂ρ, ∀ x, f y x = H x y := by
  obtain ⟨N,hn,hb,he⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
  refine ⟨fun y x => if y ∈ N then 1 else H x y,?_,?_,?_⟩
  · exact Measurable.ite (measurable_fst hb) measurable_const (hm.comp measurable_swap)
  · intro y
    by_cases hy : y ∈ N
    · simpa only [hy,ite_true] using (one_section (α := α) hν hL hA)
    · simp only [hy,ite_false]
      exact by_contra fun h => hy (hn h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with y hy
    exact fun _ => ite_eq_right_iff.mpr (fun h => False.elim (hy h))

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure ν] in
/-- Pointwise section bounds. Continuity and full
support extend both inequalities simultaneously. -/
theorem section_bounds {v : X → ℝ} (hv : Continuous v)
    (hb : ∀ᵐ x ∂ν, v x ∈ Icc L⁻¹ L) (x : X) : v x ∈ Icc L⁻¹ L :=
  closure_minimal (Subset.refl _) (isClosed_Icc.preimage hv) (Measure.dense_of_ae hb x)

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure ν] in
/-- Normalization at every future. Integration in
the past coordinate preserves continuity in the future. -/
theorem past_normalization (hm : Measurable (uncurry H))
    (hc : ∀ y, Continuous (fun x => H x y)) (hL : 1 ≤ L)
    (hb : ∀ x y, H x y ∈ Icc L⁻¹ L)
    (hi : ∀ᵐ x ∂ν, (∫ y, H x y ∂ρ) = 1) :
    ∀ x, (∫ y, H x y ∂ρ) = 1 := by
  have h : Continuous (fun x => ∫ y, H x y ∂ρ) := by
    refine continuous_of_dominated (bound := fun _ => L) (fun x => ?_) (fun x => ?_)
      (integrable_const _) (Eventually.of_forall hc)
    · exact (hm.comp ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      have hn := (inv_nonneg.mpr (zero_le_one.trans hL)).trans (hb x y).1
      rw [Real.norm_eq_abs,abs_of_nonneg hn]
      exact (hb x y).2
  exact congrFun (Measure.eq_of_ae_eq hi h continuous_const)

/-- Density version with both normalizations. The
past variable is a parameter for the continuous representatives. The
new density agrees with the old one for the product measure and has
the same bounds and exponent at every point. -/
theorem density (hν : ν univ = 1) (hL : 1 ≤ L) (hA : 0 ≤ A) (ha : 0 < α)
    (hm : Measurable (uncurry H))
    (hs : ∀ᵐ y ∂ρ, Section ν A α L (fun x => H x y))
    (hi : ∀ᵐ x ∂ν, (∫ y, H x y ∂ρ) = 1) :
    ∃ G : X → Y → ℝ, Measurable (uncurry G) ∧ uncurry G =ᵐ[ν.prod ρ] uncurry H ∧
      (∀ x y, G x y ∈ Icc L⁻¹ L) ∧
      (∀ y x x', dist (G x y) (G x' y) ≤ A * dist x x' ^ α) ∧
      (∀ y, (∫ x, G x y ∂ν) = 1) ∧ (∀ x, (∫ y, G x y ∂ρ) = 1) := by
  obtain ⟨f,hf,hsec,he⟩ := repair hν hL hA hm hs
  obtain ⟨g,hg,hv⟩ := family (K := fun _ => A) (β := fun _ => α) hf (fun _ => ha)
    (fun y => (hsec y).2.2)
  let G := fun x y => g y x
  have hG : Measurable (uncurry G) := hg.comp measurable_swap
  have heq : uncurry G =ᵐ[ν.prod ρ] uncurry H := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hG hm)).mpr
    apply (Measure.ae_ae_comm (p := fun x y => G x y = H x y)
      (measurableSet_eq_fun hG hm)).mpr
    filter_upwards [he] with y hy
    exact (hv y).2.1.trans (Eventually.of_forall hy)
  have hb (x : X) (y : Y) : G x y ∈ Icc L⁻¹ L := by
    apply section_bounds (ν := ν) (hv y).1 _ x
    filter_upwards [(hv y).2.1,(hsec y).1] with z hz ht
    rwa [hz]
  refine ⟨G,hG,heq,hb,fun y => (hv y).2.2,fun y => ?_,?_⟩
  · exact (integral_congr_ae (hv y).2.1).trans (hsec y).2.1
  · apply past_normalization (ν := ν) hG (fun y => (hv y).1) hL hb
    filter_upwards [hi,Measure.ae_ae_of_ae_prod heq] with x hx h
    exact (integral_congr_ae h).trans hx

end Flows.Framework.Representative
