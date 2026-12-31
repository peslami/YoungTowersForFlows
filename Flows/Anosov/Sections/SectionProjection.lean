module

public import Flows.Anosov.Sections.SectionNormalizedReturn
public import Flows.Anosov.Sections.SectionVisitTotal
public import Flows.Framework.Sections.SectionIntegral

/-! # Identification of the phase measure -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)


namespace UniformReturns
include H

/-- Clock at a disk return.
The equality holds in real time, including on periodic orbits. -/
theorem disk_clock (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (R : A.DiskReturn U.b (Q.origins.I ×ˢ Q.origins.J))
    (x : Q.origins.I) (y : Q.origins.J) (hx : x ∈ ⋃ i, Q.strip i) :
    let z := (x.val,y.val)
    z ∈ R.domain ∧ R.time z + Q.origins.s (R.label z).1 (R.label z).2 -
      Q.origins.s z.1 z.2 = (Q.data c).timeS x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [← Q.inverse_range c i] at hi
  obtain ⟨v,rfl⟩ := hi
  intro z
  obtain ⟨s,hp,he⟩ := (Q.branch i).returns v v.property y y.property
  have hz := R.covers z ⟨((Q.data c).inverse i v).property,y.property⟩ _ hp.1 hp.2.1
  have hr := (R.visits z hz).2.1.unique hp
  have hl := H.disk_label R i _ (show (Q.data c).inverse i v ∈ Q.strip i by
    rw [← Q.inverse_range c i]; exact ⟨v,rfl⟩) y
  rw [H.right] at hl
  have hh := (Q.origins.read_clocks (Q.branch i) ht (Q.first.prod Q.second)
    hs.gap hs.offsets (by linarith [H.bounds.1]) v.property y.property hp he).1
  rw [show c+2-2*1 = c by ring] at hh
  refine ⟨hz,?_⟩
  change R.label z = _ at hl
  rw [hl,hr]
  exact hh.symm

/-- The stable suspension projects to the flow.
Normalize the product of the rectangle measure and Lebesgue
measure by the mean stable return. -/
theorem projection [IsFiniteMeasure m]
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1) :
    let r := (Q.data c).timeS
    Integrable r B.ξ ∧ m (Q.origins.I ×ˢ Q.origins.J) = (ENNReal.ofReal (∫ x, r x ∂B.ξ))⁻¹ ∧
    MeasurePreserving (fun z : (Q.origins.I × Q.origins.J) × ℝ =>
      A.act z.2 (Q.origins.oS z.1.1 z.1.2)) (lift B.ρ (r ∘ Prod.fst)) μ := by
  intro r
  let D := Q.origins.I ×ˢ Q.origins.J
  let f := Prod.map (Subtype.val : Q.origins.I → ℝ) (Subtype.val : Q.origins.J → ℝ)
  have hf (z) : f z ∈ D := ⟨z.1.property,z.2.property⟩
  let _ : CompactSpace Q.origins.I := isCompact_iff_compactSpace.mp Q.first
  let _ : CompactSpace Q.origins.J := isCompact_iff_compactSpace.mp Q.second
  let _ : Nonempty (Q.origins.I × Q.origins.J) := ⟨⟨_,Q.origins.ha⟩,⟨_,Q.origins.hd⟩⟩
  have hd := Q.first.prod Q.second
  obtain ⟨R⟩ := disk_return hd Q.origins.target U.pos (tube Q)
  obtain ⟨_,_,g,_,hg,_,hg'⟩ := Q.origins.borel_origins hd
  have ho : ∀ i ∈ D, ∀ j ∈ D, g i - g j ≤ 2 := by
    intro i hi j hj
    rw [(hg' _ hi).1,(hg' _ hj).1]
    linarith only [(abs_le.mp (hs.offsets i hi).1).2,(abs_le.mp (hs.offsets j hj).1).1]
  have hcov : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
  have hn : ∀ᵐ x ∂B.ξ, 0 ≤ r x := hcov.mono fun x hx => H.bounds.1.le.trans (H.lower x hx)
  have hc : ∀ᵐ z ∂m D • B.ρ, R.time (f z) + g (R.label (f z)) - g (f z) = r z.1 := by
    apply Measure.ae_smul_measure
    filter_upwards [B.fst.quasiMeasurePreserving.ae hcov] with z hz
    obtain ⟨h₁,h₂⟩ := H.disk_clock hs ht R z.1 z.2 hz
    change f z ∈ R.domain at h₁
    rw [(hg' _ (R.visits _ h₁).1).1,(hg' _ (hf z)).1]
    exact h₂
  have hm := time_measurable Q c
  obtain ⟨hI,hM,hP,_⟩ := R.normalized hi hv he hμ hd (fun _ h => Q.pair_labels h.1 h.2)
    (ENNReal.toReal_pos_iff.mp B.pos).1.ne' hs.gap hg ho (by linarith [H.bounds.1])
    B.fst hm hn B.embed (Subtype.val_injective.prodMap Subtype.val_injective) hf hc
  refine ⟨hI,hM,?_⟩
  have hnorm : (∫⁻ p, ENNReal.ofReal ((r ∘ Prod.fst) p) ∂B.ρ) =
      ENNReal.ofReal (∫ x, r x ∂B.ξ) := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
      ENNReal.ofReal_toReal hI.lintegral_lt_top.ne]
    exact B.fst.lintegral_comp hm.ennreal_ofReal
  rw [lift,hnorm]
  have hg'' : (fun z : Q.origins.I × Q.origins.J => A.act (g (f z)) (disk U.b (f z))) =
      (fun z => Q.origins.oS z.1 z.2) := by
    funext z
    rw [(hg' _ (hf z)).1]
    rfl
  convert hP using 1
  · funext z
    exact congrArg (A.act z.2) (congrFun hg'' z.1).symm
  rfl

/-- Segment formula for the original measure. -/
theorem segment [IsFiniteMeasure m]
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (g : M → ℝ) (L : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ p, g p ∂μ) = (∫ x, (Q.data c).timeS x ∂B.ξ)⁻¹ *
      ∫ p, A.borelFlow.segment g (Q.origins.oS p.1 p.2) ((Q.data c).timeS p.1) ∂B.ρ := by
  obtain ⟨hI,_,hP⟩ := H.projection B hs ht hi hv he hμ
  have : IsFiniteMeasure B.ρ := ⟨B.unit.trans_lt ENNReal.one_lt_top⟩
  have hcov : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
  have hn := (B.fst.quasiMeasurePreserving.ae hcov).mono
    (fun z hz => H.bounds.1.le.trans (H.lower z.1 hz))
  have hm := time_measurable Q c
  have hs' := SectionMap.projected_integral (ψ := A.borelFlow) (hm.comp measurable_fst)
    Q.coordinates.1 (B.fst.integrable_comp_of_integrable hI) hn hg hb
  have hi' : (∫ x, (Q.data c).timeS x ∂B.ξ) =
      ∫ z, ((Q.data c).timeS ∘ Prod.fst) z ∂B.ρ := by
    rw [← B.fst.map_eq,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [hi',← hP.map_eq]
  exact hs'

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov
