module

public import Flows.Framework.Criteria.ConversePastGauge

/-! # The one-box converse with exceptional sets in both pasts -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
variable (W : V.recode.Realization)
variable {Z : Set X} {U : Set (X → ℝ≥0∞)} {C c γ b β α : ℝ}

/-- Full bands after recoding.
For each scale keep the same triple measures. The projected
majorant agrees with the original gauge along both selected pairs
for almost every anchor and on all their finite continuations. -/
theorem recode_full_bands (hC : 0 < C)
    (h : SmallDyadic fun r => ∃ D, Boxes.Band T.B T.ν V.stableMeasure Z U C c γ b β α r D ∧
      (univ,univ) ∈ D.boxes) :
    FullBoxBands V.recode.B T.ν W.stableMeasure Z U β b C c γ := by
  let _ : IsFiniteMeasure W.stableMeasure := ⟨W.stable_mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨δ,hδ,hs⟩ := h
  refine ⟨δ,hδ,fun r hr hrδ hdr => ?_⟩
  obtain ⟨D,hD,hu⟩ := hs r hr hrδ hdr
  refine ⟨V.pastMajorant D C,fun x z => .of_forall (V.pastMajorant_bound D hC x z),?_⟩
  intro ρ hd hρ
  obtain ⟨σ,hw⟩ := hD.triples ρ hd hρ _ hu
  have he : EndpointBounds T.B.shift T.ν V.stableMeasure Z U C c γ ρ σ := by
    simpa only [Boxes.past_univ V.stable_mass,inter_univ] using hw.estimates
  have ha := hw.follows
  simp only [inter_univ] at ha
  have hz : GaugeSizeAE D.gauge T.ν V.stableMeasure Z C ρ σ := by
    simpa only [inter_univ,Measure.restrict_univ,GaugeSizeAE] using hw.size
  refine ⟨σ,he.project T.shift V.project_measurable (V.recode_stable W) le_rfl,?_,?_⟩
  · filter_upwards [hz,ha] with z hsz haz
    filter_upwards [hsz,haz] with p hs' ha'
    have h₁ := V.pastMajorant_eq W hu (ha'.1 [])
    have h₂ := V.pastMajorant_eq W hu (ha'.2 [])
    rw [← V.recode_stable W] at hs'
    filter_upwards [h₁,h₂,ae_of_ae_map V.project_measurable.aemeasurable hs'] with a he₁ he₂ hp
    change V.pastMajorant D C z p.1 a = D.gauge z p.1 (V.project a) at he₁
    change V.pastMajorant D C p.1 p.2.1 a = D.gauge p.1 p.2.1 (V.project a) at he₂
    rw [he₁,he₂]
    exact hp
  exact ha.mono fun _ hz' => hz'.mono fun _ hp =>
    ⟨V.pastMajorant_along W hu hp.1,V.pastMajorant_along W hu hp.2⟩

/-- For Proposition 4.2. One-box converse.
The gauge inequality may have exceptional pasts in both arguments.
Only the pair estimates along the selected continuations are used. -/
theorem recode_star_ae (hb : b < 1) (hβ : 0 < β) (hC : 0 < C)
    (h : SmallDyadic fun r => ∃ D, Boxes.Band T.B T.ν V.stableMeasure Z U C c γ b β α r D ∧
      (univ,univ) ∈ D.boxes) :
    ∃ L η : ℝ, C ≤ L ∧ 0 < η ∧
      F5Star V.recode.B.shift V.recode.ν W.stableMeasure Z U η L c γ := by
  let _ : IsFiniteMeasure W.stableMeasure := ⟨W.stable_mass.trans_lt ENNReal.one_lt_top⟩
  have hp : CommonPrefixes V.recode.B (id : V.retained → V.retained) :=
    commonPrefixes_subtype id (fun a => V.tail_mem a.property) V.head_drop
  have hn : W.stableMeasure ≠ 0 := by
    intro h0
    have he := W.stable_mass
    rw [h0] at he
    exact zero_ne_one he
  exact symbolic_of_fullBox (B := V.recode.B) (π := id) V.recode.strip_estimates
    (zero_le_one.trans V.recode.constant) V.recode.future.2.2.2 V.recode.distortion.contracts
    V.recode.shift hp measurable_id Measure.map_id hn hb hβ hC (V.recode_full_bands W hC h)

end
end Flows.Framework.YoungStructure.Realization
