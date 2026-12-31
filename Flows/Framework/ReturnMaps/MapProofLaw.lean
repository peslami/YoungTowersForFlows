module

public import Flows.Framework.ReturnMaps.MapIterate

/-! # The ungrouped laws and the conditional conclusion for a map -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework.MapSection
open Tower Past
variable {S X ι M : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
    [Countable ι] [MeasurableSingletonClass ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MetricSpace M]
attribute [local instance] PiNat.metricSpace

/-- Conclusion for a section. The alignment supplies
the two origins and their return identities. The same invariant measure
and the same origins are used at every grouping length. The proposition
E is the exponential integral condition on the original section. -/
def FromMap (D : MapSection P X ι) (μ : Measure X) (E : Prop) (γ : ℝ) : Prop :=
  ∃ _ : MetricSpace X, ∃ (H : Alignment D.rectangle) (ν : Measure X)
    (q : ι → X → ℝ) (lam ζ K : ℝ),
    BorelCoordinate X ∧ BorelCoordinate (ℕ → ι) ∧
    ν univ = 1 ∧ ν.IsOpenPosMeasure ∧ μ ≪ ν ∧ ν ≪ μ ∧
    StripLaw (branches H) q D.F D.rectangle.strip ν ∧
    Past.Distortion (branches H) q lam ζ K ∧ ζ ≤ 1 ∧ ζ ≤ γ ∧
    (∀ i y v, dist ((branches H).stable i y) ((branches H).stable i v) ≤ lam * dist y v) ∧
    (∃ J : ℝ, ∀ x z y, |H.shift x y - H.shift z y| ≤ J * dist x z ^ ζ) ∧
    Integrable H.timeS ν ∧
    ∃ c : ℝ, ∃ hc : 0 < c, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∃ hs : ∀ x, c ≤ elapsed D.F H.timeS n x,
      (∀ w : Fin n → ι, ∀ y, c ≤ (branches H).wordTime (List.ofFn w) y) ∧
      ∀ ρ A : ℝ, 0 < ρ → ρ < 1 →
      TimeEstimates ψ H.stable H.unstable
        ⟨D.F^[n],elapsed D.F H.timeS n,⋃ w, blockStrip D.F D.rectangle.strip n w,
          c,hc,fun x _ => hs x⟩ ρ ζ A →
      ∃ T : YoungStructure ψ X (ℕ → ι) (Fin n → ι),
        T.B = (branches H).block D.F n ∧ T.b = H.stable ∧ T.u = H.unstable ∧
        T.F = D.F^[n] ∧ T.A = blockStrip D.F D.rectangle.strip n ∧
        T.ν = ν ∧ T.ζ = ζ ∧ T.q = blockWeight (branches H) q n ∧
        (E → T.ExponentialTail)

variable [BorelSpace M] [TopologicalSpace.SeparableSpace M] [StandardBorelSpace X]
    {D : MapSection P X ι} {μ : Measure X} {q : ι → X → ℝ} {C α β γ K c L : ℝ}

/-- One choice of distance, exponent and invariant measure.
The exponent can be made at most any given positive exponent γ before
the time estimates are imposed. -/
theorem QuotientLaw.from_map (g : QuotientLaw D μ q) (hi : Injective D.labels)
    (h : Variation D C α) (x₀ : X) (y₀ : ℕ → ι) (a : ℝ) (hK : 0 ≤ K)
    (hq : ∀ i x z n, D.common x z n → |Real.log (q i x) - Real.log (q i z)| ≤ K * β ^ n)
    (hb : 0 < β) (hb' : β < 1) (hγ : 0 < γ)
    (hc : 0 < c) (hl : ∀ p, c ≤ P.τ p) (hL : 0 < L) (ht : ∀ p, |P.τ p| ≤ L)
    (hint : Integrable (fun x => (D.length (D.label x) : ℝ)) μ)
    {E : Prop} (he : E → ∃ b : ℝ, 0 < b ∧
      Integrable (fun x => Real.exp (b * D.length (D.label x))) μ) :
    FromMap D μ E γ := by
  let _ := h.futureMetric hi
  let H := h.alignment x₀ y₀ a
  have hp := Real.sqrt_pos.mpr h.positive
  have hs : Real.sqrt α < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h.strict)
  obtain ⟨r,hr,hr',hrb⟩ := cylinder_exponent hp hs hb hb'
  let ζ := min r γ
  have hz : 0 < ζ := lt_min hr hγ
  have hz' : ζ ≤ 1 := (min_le_left _ _).trans hr'
  have he' : β ≤ Real.sqrt α ^ ζ :=
    hrb.trans (Real.rpow_le_rpow_of_exponent_ge hp hs.le (min_le_left _ _))
  have hm : max (Real.sqrt α) (1/2) < 1 := max_lt hs (by norm_num)
  obtain ⟨v,hv,hfull,ha,hν,gs,d,hint',hexp⟩ :=
    g.normalize hi h H hK hq hb hz he' (le_max_left _ _) hm hL ht hint
  have hx := h.future_coordinate hi
  have hreg (x z : X) (y : ℕ → ι) :
      |H.shift x y - H.shift z y| ≤ 5 * C * (1-α)⁻¹ * dist x z ^ ζ := by
    refine (h.shift_lipschitz hi x₀ y₀ a x z y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with heq | hpos
      · rw [← heq,Real.zero_rpow hz.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos (hx.2.2.2 x z) hz'
    · exact mul_nonneg (mul_nonneg (by norm_num) h.constant)
        (inv_nonneg.mpr (sub_nonneg.mpr h.strict.le))
  refine ⟨h.futureMetric hi,H,_,_,_,_,_,hx,past_coordinate,hv,hfull,ha,hν,gs,d,hz',
    min_le_right _ _,fun i y v => (prepend_contract i y v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),
    ⟨_,hreg⟩,hint',c,hc,?_⟩
  filter_upwards [positive_blocks H hc hl c] with n hn
  refine ⟨hn.1,hn.2.1,hn.2.2,fun ρ A hρ hρ' htime => ?_⟩
  obtain ⟨T,hT,hbT,hu,hF,hA,hν',hζ,hqT,htail⟩ :=
    young H hx hv hfull gs d hz' (le_max_right _ _) hreg hint' hn.1 hc hn.2.1 hn.2.2 hρ hρ' htime
  refine ⟨T,hT,hbT,hu,hF,hA,hν',hζ,hqT,fun e => ?_⟩
  obtain ⟨b,hpos,hi'⟩ := he e
  exact htail (b/L) (div_pos hpos hL) (hexp b hpos hi')

end Flows.Framework.MapSection
