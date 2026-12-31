module

public import Flows.Anosov.Sections.SectionCommon

/-! # The Young structure of the first return -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)
namespace UniformReturns

/-- Measurability of the stable clock. -/
theorem time_measurable (Q : PlaqueDomain U) (c : ℝ) : Measurable (Q.data c).timeS := by
  have hd := Q.first.prod Q.second
  have he := (Q.origins.origin_continuity hd).1
  exact (A.afterTime_measurable (hd.image_of_continuousOn he).isClosed c).comp
    (he.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun x => ⟨x.property,Q.origins.hd⟩)).measurable

include H

/-- The mean time from the exponential moment.
Only defined departures enter the almost everywhere bound. -/
theorem mean {a : ℝ} (ha : 0 < a)
    (hm : Integrable (fun x => exp (a * (Q.data c).timeS x)) B.ξ) :
    Integrable (Q.data c).timeS B.ξ := by
  have ht := time_measurable Q c
  apply (hm.div_const a).mono' ht.aestronglyMeasurable
  have hs : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (H.bounds.1.trans_le (H.lower x hx)),le_div_iff₀ ha,mul_comm]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

set_option maxHeartbeats 1000000 in
/-- Young structure on the first-return rectangle.
The labels are one-letter words. Every realization projects to
the normalized transverse measure and has the same segment integrals. -/
theorem young [IsFiniteMeasure m] (hi : Transverse.InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (hβ : 0 < β)
    (hn : (interior Q.origins.I).Nonempty)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hm : Integrable (fun x => exp (a * (Q.data c).timeS x)) B.ξ) :
    letI : MeasurableSpace Q.Index := ⊤
    ∃ Y : YoungStructure A.borelFlow Q.origins.I Q.origins.J (Fin 1 → Q.Index),
      Y.ExponentialTail ∧ Y.B = (Q.data c).block Q.next 1 ∧
      Y.b = (fun p => Q.origins.oS p.1 p.2) ∧ Y.u = (fun p => Q.origins.oU p.1 p.2) ∧
      Y.F = Q.next ∧ Y.A = blockStrip Q.next Q.strip 1 ∧ Y.ν = B.ξ ∧ Y.ζ = min β ζ ∧
      0 < (∫ x, (Q.data c).timeS x ∂B.ξ) ∧
      ∀ V : Y.Realization, MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m B.ρ ∧
        ∀ (g : M → ℝ) (L : ℝ), Measurable g → (∀ p, |g p| ≤ L) →
          (∫ x, g x ∂V.phaseMeasure) =
            (∫ x, (Q.data c).timeS x ∂B.ξ)⁻¹ * ∫ p, A.borelFlow.segment g
              (Q.origins.oS p.1 p.2) ((Q.data c).timeS p.1) ∂B.ρ := by
  let _ := A.compact
  let _ : Countable Q.Index := H.strips.countable.to_subtype
  let _ : MeasurableSpace Q.Index := ⊤
  let _ : MeasurableSingletonClass Q.Index := ⟨fun _ => trivial⟩
  obtain ⟨G,hG⟩ := H.rectangle B hi hv hβ
  obtain ⟨hc,hr,hr',hz,hz',_,_⟩ := H.bounds
  obtain ⟨h₁,h₂,_⟩ := B.positive hβ
  obtain ⟨l,u,D,hl,hD,hL,hU,hH⟩ := weight_bounds (ζ := ζ) B hβ hx
  obtain ⟨hs,hu,hd,hb⟩ := Q.coordinates
  have hts := time_measurable Q c
  obtain ⟨Y,hB,hs',hu',hf,hA,hν,hζ,_,hpos,hV⟩ := hG.young (ψ := A.borelFlow)
    (coordinate _ Q.first hx) (coordinate _ Q.second hy) h₁ h₂ (full B hn)
    hU hl hL hD hH hr hr' (lt_min hβ hz) ((min_le_right _ _).trans hz')
    (fun i x z => (H.clocks (Q.branch i)).2.2.1 _ x.property _ z.property)
    (fun i y v => (H.clocks (Q.branch i)).2.2.2.1 _ y.property _ v.property)
    hs hu hd hb (H.regular β hx) (fun x y => Q.origins.origins x y)
    hts (fun i => (H.clocks (Q.branch i)).2.1)
    (fun i x h y => (H.identities i x h y).1)
    (fun i x h y => (H.identities i x h y).2.1)
    (fun i x h y => (H.identities i x h y).2.2)
    (H.mean B ha hm) (Nat.zero_lt_succ 0) hc H.one_lower H.one_past hr hr' (H.reduce β hx _ rfl)
  refine ⟨Y,⟨a,ha,?_⟩,hB,hs',hu',by simpa using hf,hA,hν,hζ,hpos,hV⟩
  rw [hν,hB]
  simpa only [BranchData.block,elapsed,add_zero] using hm

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov
