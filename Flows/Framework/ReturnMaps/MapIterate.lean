module

public import Flows.Framework.ReturnMaps.MapYoung

/-! # Iterates of a suspension section with quotient weights -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι]
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
open Topology
variable [MetricSpace M] [BorelSpace M] [TopologicalSpace.SeparableSpace M]
    {μ : Measure X} {q : ι → X → ℝ} {lam ζ K J c r L : ℝ} {k : ℕ}
variable [StandardBorelSpace X] {β : ℝ}

/-- Iterates from the quotient data. The measure,
origins and exponent are fixed before choosing the grouping length.
For every sufficiently large length the orbit estimates on the
grouped return suffice. The exponential integral of the section
length is needed only for the final tail assertion. -/
theorem QuotientLaw.iterates (g : QuotientLaw D μ q) (hi : Injective D.labels)
    (h : Variation D C α) (x₀ : X) (y₀ : ℕ → ι) (a : ℝ) (hK : 0 ≤ K)
    (hq : ∀ i x z n, D.common x z n → |Real.log (q i x) - Real.log (q i z)| ≤ K * β ^ n)
    (hb : 0 < β) (hz : 0 < ζ) (hz' : ζ ≤ 1) (he : β ≤ Real.sqrt α ^ ζ)
    (hc : 0 < c) (hl : ∀ p, c ≤ P.τ p) (hL : 0 < L) (ht : ∀ p, |P.τ p| ≤ L)
    (hint : Integrable (fun x => (D.length (D.label x) : ℝ)) μ) :
    let _ := h.futureMetric hi
    let H := h.alignment x₀ y₀ a
    ∃ v : X → ℝ, μ ≪ adjustedMeasure μ v ∧ adjustedMeasure μ v ≪ μ ∧
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ hs : ∀ x, c ≤ elapsed D.F H.timeS n x,
      ∀ ρ A : ℝ, 0 < ρ → ρ < 1 →
      TimeEstimates ψ H.stable H.unstable
        ⟨D.F^[n],elapsed D.F H.timeS n,⋃ w, blockStrip D.F D.rectangle.strip n w,
          c,hc,fun x _ => hs x⟩ ρ ζ A →
      ∃ T : YoungStructure ψ X (ℕ → ι) (Fin n → ι),
        T.B = (branches H).block D.F n ∧ T.b = H.stable ∧ T.u = H.unstable ∧
        T.F = D.F^[n] ∧ T.A = blockStrip D.F D.rectangle.strip n ∧
        T.ν = adjustedMeasure μ v ∧ T.ζ = ζ ∧
        T.q = blockWeight (branches H) (adjustedWeight (branches H) q v) n ∧
        ∀ b : ℝ, 0 < b → Integrable (fun x => Real.exp (b * D.length (D.label x))) μ →
          T.ExponentialTail := by
  intro metricX H
  have hm : max (Real.sqrt α) (1/2) < 1 :=
    max_lt ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using h.strict)) (by norm_num)
  obtain ⟨v,hv,hfull,ha,hb',gs,d,hint',hexp⟩ :=
    g.normalize hi h H hK hq hb hz he (le_max_left _ _) hm hL ht hint
  refine ⟨v,ha,hb',?_⟩
  have hx := h.future_coordinate hi
  have hreg (x z : X) (y : ℕ → ι) :
      |H.shift x y - H.shift z y| ≤ 5 * C * (1-α)⁻¹ * dist x z ^ ζ := by
    refine (h.shift_lipschitz hi x₀ y₀ a x z y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with heq | hp
      · rw [← heq,Real.zero_rpow hz.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hp (hx.2.2.2 x z) hz'
    · exact mul_nonneg (mul_nonneg (by norm_num) h.constant)
        (inv_nonneg.mpr (sub_nonneg.mpr h.strict.le))
  filter_upwards [positive_blocks H hc hl c] with n hn
  refine ⟨hn.1,hn.2.1,fun ρ A hr hr' htime => ?_⟩
  obtain ⟨T,hT,hbT,hu,hF,hA,hν,hζ,hqT,htail⟩ :=
    young H hx hv hfull gs d hz' (le_max_right _ _) hreg hint' hn.1 hc hn.2.1 hn.2.2 hr hr' htime
  exact ⟨T,hT,hbT,hu,hF,hA,hν,hζ,hqT,fun b hpos hi' =>
    htail (b/L) (div_pos hpos hL) (hexp b hpos hi')⟩

end MapSection
end Flows.Framework
