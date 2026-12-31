import Flows.Billiards3D.Towers.JoinRestrictedMaps

/-! # Invariance and inverse after restriction to the support -/

open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal Classical
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {H : A.I × A.J → ℝ} {L : ℝ}
    (R : Steps S) [MetricSpace A.I] [BorelSpace A.I] [SecondCountableTopology A.I]

/-- Transfer by inclusion of the restricted product. -/
theorem transfer (h₁ : A.Q1 H L)
    {f : A.first.support × A.J → A.first.support × A.J}
    {g : A.I × A.J → A.I × A.J} (hf : Measurable f) (hg : MeasurePreserving g A.mass A.mass)
    (he : A.includePair ∘ f =ᵐ[A.retained H] g ∘ A.includePair) :
    MeasurePreserving f (A.retained H) (A.retained H) := by
  refine ⟨hf,A.include_meas.map_injective ?_⟩
  rw [Measure.map_map A.include_meas.measurable hf,Measure.map_congr he,
    ← Measure.map_map hg.measurable A.include_meas.measurable,(A.include_mass h₁).map_eq,hg.map_eq]

/-- Both restricted maps preserve the density and are inverse almost everywhere. -/
theorem invertible (hT : T.FiniteHorizon) (h₁ : A.Q1 H L) (u : A.first.support)
    (D : Set A.J) (hm : MeasurableSet D) (hd : ∀ᵐ y ∂A.second, y ∈ D) :
    MeasurePreserving (A.advance R u) (A.retained H) (A.retained H) ∧
    MeasurePreserving (A.retreat R u D) (A.retained H) (A.retained H) ∧
    ∀ᵐ p ∂A.retained H, A.retreat R u D (A.advance R u p) = p := by
  obtain ⟨hn,hp⟩ := A.maps_ae R hT h₁ u D hd
  have ha := A.transfer h₁ (A.advance_meas R u) (A.revisit_preserves hT R.next_mass) hn
  have hb := A.transfer h₁ (A.retreat_meas R u hm) (A.revisit_preserves hT R.prev_mass) hp
  refine ⟨ha,hb,?_⟩
  filter_upwards [hn,ha.quasiMeasurePreserving.ae hp,
    (A.include_mass h₁).quasiMeasurePreserving.ae (A.hit_positive hT R.next_mass)] with p he hg hh
  apply A.include_meas.injective
  exact hg.trans ((congrArg (A.revisit R.prev) he).trans
    (A.revisit_inv R.next_maps R.prev_next hh).2)

end Flows.Billiards3D.Section.Block
