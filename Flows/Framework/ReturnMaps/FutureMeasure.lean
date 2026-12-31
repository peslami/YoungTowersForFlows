module

public import Flows.Framework.ReturnMaps.FutureDistortion
public import Flows.Framework.ReturnMaps.MapTail
public import Flows.Framework.InvariantDensity.InvariantDensity

/-! # Invariant future measure and the adjusted return time -/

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
variable [Countable ι] [MeasurableSingletonClass ι] {μ : Measure X} {q : ι → X → ℝ}
variable [TopologicalSpace ι] [DiscreteTopology ι] [StandardBorelSpace X]
    {β K ζ lam L : ℝ}

/-- Invariant quotient. The normalized weights
satisfy the strip identity. The change of density preserves
integrability of the stable clock and its exponential estimate. -/
theorem QuotientLaw.normalize (g : QuotientLaw D μ q) (hi : Injective D.labels)
    (h : Variation D C α) (H : Alignment D.rectangle) (hK : 0 ≤ K)
    (hq : ∀ i x z n, D.common x z n → |Real.log (q i x) - Real.log (q i z)| ≤ K * β ^ n)
    (hb : 0 < β) (hz : 0 < ζ) (he : β ≤ Real.sqrt α ^ ζ)
    (hl : Real.sqrt α ≤ lam) (hs : lam < 1)
    (hL : 0 < L) (ht : ∀ p, |P.τ p| ≤ L)
    (hint : Integrable (fun x => (D.length (D.label x) : ℝ)) μ) :
    let _ := h.futureMetric hi
    ∃ v : X → ℝ, adjustedMeasure μ v univ = 1 ∧ (adjustedMeasure μ v).IsOpenPosMeasure ∧
      μ ≪ adjustedMeasure μ v ∧ adjustedMeasure μ v ≪ μ ∧
      StripLaw (branches H) (adjustedWeight (branches H) q v) D.F D.rectangle.strip
        (adjustedMeasure μ v) ∧
      Past.Distortion (branches H) (adjustedWeight (branches H) q v)
        lam ζ (2 * distortionBound lam ζ K) ∧
      Integrable H.timeS (adjustedMeasure μ v) ∧
      ∀ c : ℝ, 0 < c → Integrable (fun x => Real.exp (c * D.length (D.label x))) μ →
        Integrable (fun x => Real.exp (c / L * H.timeS x)) (adjustedMeasure μ v) := by
  intro metricX
  let _ := (h.future_coordinate hi).2.1
  let _ : μ.IsOpenPosMeasure := g.support hi h
  let _ : IsFiniteMeasure μ := ⟨by rw [g.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨v,_,_,hm,hfull,ha,hb',hlaw,hd,_,htrans⟩ :=
    (g.reference hi H).normalize (g.distortion hi h H hK hq hb hz he hl hs)
  exact ⟨v,hm,hfull,ha,hb',hlaw,hd,htrans _ (integrable_stable H ht hint),
    fun _ hc hc' => htrans _ (exponential_stable H hL ht hc hc')⟩

end MapSection
end Flows.Framework
