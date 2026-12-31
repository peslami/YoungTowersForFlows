module

public import ErgodicTheory.NaturalExtension.Marginal

/-! # Natural extension and product density

The extension is on symbolic pasts. Its second marginal is defined
before projecting pasts to the geometric stable coordinate.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace Flows.Framework
open Past
variable {ι X Y : Type*} [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι]

/-- For Lemma 2.5. Natural extension with density. The cylinder
identity specifies the measures at all futures. The two inverses are
required to agree with the identity only up to null sets. -/
structure NaturalExtension (B : BranchData X Y ι) (q : ι → X → ℝ)
    (F : X → X) (A : ι → Set X) (ν : Measure X) (ζ : ℝ) where
  label : X → ι
  measurable_label : Measurable label
  strip : ∀ᵐ x ∂ν, x ∈ A (label x)
  K : Kernel X (ℕ → ι)
  cylinders : CylinderMass B q (fun x => K x)
  normalized : ∀ x, K x univ = 1
  m : Measure (X × (ℕ → ι))
  disintegration : m = ν ⊗ₘ K
  marginal : m.fst = ν
  mass : m.snd univ = 1
  left : backward B ∘ forward F label =ᵐ[m] id
  right : forward F label ∘ backward B =ᵐ[m] id
  inverse_preserves : MeasurePreserving (backward B) m m
  preserves : MeasurePreserving (forward F label) m m
  H : X → (ℕ → ι) → ℝ
  measurable : Measurable (Function.uncurry H)
  joint : m = (ν.prod m.snd).withDensity (fun p => ENNReal.ofReal (H p.1 p.2))
  conditional : ∀ x, K x = m.snd.withDensity (fun u => ENNReal.ofReal (H x u))
  bounds : ∃ L : ℝ, 0 < L ∧ ∀ x u, L⁻¹ ≤ H x u ∧ H x u ≤ L
  holder : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y u, |H x u - H y u| ≤ D * dist x y ^ ζ
  past_integral : ∀ x, (∫⁻ u, ENNReal.ofReal (H x u) ∂m.snd) = 1
  future_integral : ∀ u, (∫⁻ x, ENNReal.ofReal (H x u) ∂ν) = 1

variable [Countable ι] [MeasurableSingletonClass ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {lam ζ C : ℝ}

/-- Lemma 2.5 (Natural extension). The strip integral identities,
invariance and distortion suffice. The construction uses no continuity
of the density in the symbolic past. -/
theorem StripLaw.exists_naturalExtension (g : StripLaw B q F A ν)
    (d : Distortion B q lam ζ C) (hν : ν univ = 1) :
    Nonempty (NaturalExtension B q F A ν ζ) := by
  obtain ⟨z, _⟩ := nonempty_of_measure_ne_zero (hν.trans_ne one_ne_zero)
  obtain ⟨K, h⟩ := exists_cylinderMass B g.positive (g.total d.exponent d.logs)
  obtain ⟨label, hl, hs⟩ := g.select
  obtain ⟨hi, hj, hb, hf⟩ := g.extension h hl hs
  let D := distortionBound lam ζ C
  exact ⟨{
    label := label
    measurable_label := hl
    strip := hs
    K := h.kernel g
    cylinders := h
    normalized := h.mass
    m := ν ⊗ₘ h.kernel g
    disintegration := rfl
    marginal := Measure.fst_compProd _ _
    mass := by rw [Measure.snd_univ, ← Measure.fst_univ, Measure.fst_compProd, hν]
    left := hi
    right := hj
    inverse_preserves := hb
    preserves := hf
    H := density B q ν z
    measurable := d.density_measurable ν g.inverse g.measurable z
    joint := h.joint g d hν z
    conditional := h.conditional g d hν z
    bounds := ⟨Real.exp D / Real.exp (-D), div_pos (Real.exp_pos _) (Real.exp_pos _),
      d.density_bounds hν z⟩
    holder := ⟨Real.exp D * D / Real.exp (-D),
      div_nonneg (mul_nonneg (Real.exp_pos _).le d.geometric.1) (Real.exp_pos _).le,
      d.density_holder hν z⟩
    past_integral := h.density_past g d hν z
    future_integral := d.density_future hν g.inverse g.measurable z
  }⟩

end Flows.Framework
