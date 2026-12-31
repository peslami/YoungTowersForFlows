module

public import Flows.Framework.Sections.SectionSignedMean

/-! # Young structures for sufficiently long section words -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)
open Tower
variable (H : Alignment (k.chart h).rectangle) [IsFiniteMeasure μ]
variable [MetricSpace M] [BorelSpace M] [TopologicalSpace.SeparableSpace M]
    [MetricSpace Y] {ζ c a b L U J K lam β r W : ℝ}

/-- Young structure on the words. Keep the
precise branch maps and the two measures needed for the box estimates. -/
def Grouped (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)
    (H : Alignment (k.chart h).rectangle) (n : ℕ) : Prop :=
  ∃ T : YoungStructure ψ ν.support Y (Fin n → D.Positive P.f ν),
    T.ExponentialTail ∧ T.B = (k.branches h H).block k.advance n ∧
    T.b = H.stable ∧ T.u = H.unstable ∧ T.F = k.advance^[n] ∧
    T.A = blockStrip k.advance k.piece n ∧ T.ν = ν.comap Subtype.val ∧
    ∀ V : T.Realization, V.phaseMeasure = P.phase μ ∧ V.stableMeasure = m ∧
      MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m ((k.chart h).normalized μ)

set_option maxHeartbeats 800000 in
/-- Assembly of the signed rectangle. The lower roof
bound is used on groups of returns. The exponential integral is first
proved for a single signed stable time. -/
theorem young (hx : BorelCoordinate X) (hy : BorelCoordinate Y)
    (hs : MeasurePreserving P.f μ μ) (hp : μ (range D.point) ≠ 0)
    (hm : P.phase μ univ = 1)
    (ht : ∀ p, P.τ p ∈ Icc a b) (ha : 0 < a) (hb : 0 < b)
    (h₄ : SectionVisits P.f μ (range D.point) β r W)
    (hβ : 0 < β) (hr : 0 < r) (hW : 0 ≤ W)
    (h₈ : H.Late c K) (hc : 0 < c) (hK : 0 < K)
    (hu : ψ.UnstableTests H.unstable ζ U) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hg : ∀ x z y, |H.shift x y - H.shift z y| ≤ J * dist x z ^ ζ)
    (h₀ : 0 < lam) (h₁ : lam < 1)
    (hf : ∀ i x z, dist (k.back i x) (k.back i z) ≤ lam * dist x z)
    (he : ∀ i y v, dist ((k.chart h).e i y) ((k.chart h).e i v) ≤ lam * dist y v)
    {G : ν.support × Y → ℝ} {O : ℝ}
    (hd : RectangleLaw (k.branches h H) k.advance k.piece (k.chart h).rectangle.R
      (ν.comap Subtype.val) m ((k.chart h).normalized μ) G)
    (hL : 0 < L) (hG : ∀ p, G p ∈ Icc L⁻¹ L)
    (hO : 0 ≤ O) (hreg : ∀ x z y, |G (x,y)-G (z,y)| ≤ O * dist x z ^ ζ) :
    ∀ᶠ n : ℕ in atTop, k.Grouped h H n := by
  have hi : Integrable P.τ μ := Integrable.of_bound P.roof_measurable.aestronglyMeasurable b
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (ha.trans_le (ht p).1)]
      exact (ht p).2)
  have hv := h₄.hit hβ hr
  have hin := k.integrable h H hs hv hp hi
  obtain ⟨d,hd',hde⟩ := k.exponential h hs hp h₄ hβ hr hW hb (fun p => (ht p).2) H
  have hfst : ((k.chart h).normalized μ).fst = ν.comap Subtype.val := hd.fst.map_eq
  rw [hfst] at hin hde
  have hν : (ν.comap (Subtype.val : ν.support → X)) univ = 1 := by
    simpa using ((inclusion ν).measure_preimage MeasurableSet.univ.nullMeasurableSet).trans h.future
  obtain ⟨hs',hu',hsh⟩ := H.measurable_origins
  filter_upwards [k.long_clocks h H ha (fun p => (ht p).1),eventually_gt_atTop 0] with n hn hn'
  let E : PartialReturn ν.support :=
    ⟨k.advance^[n],elapsed k.advance H.timeS n,⋃ w, blockStrip k.advance k.piece n w,
      1,one_pos,hn.1⟩
  have ht' := h₈.estimates hc hK hu E
  have hlt := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) E.positive)
  obtain ⟨T,hB,hb',hu'',hF,hA,hν',_,_,_,hV⟩ :=
    hd.young (support_coordinate hx ν) hy hν h.past (support_positive ν)
      (fun p => (hG p).2) (inv_pos.mpr hL) (fun p => (hG p).1) hO hreg h₀ h₁ hz hz'
      hf he hs' hu' hsh ⟨_,fun x y => (H.bounds (x,y)).2.2⟩ hg H.origin
      H.clocks.1 H.clocks.2 (fun i x h y => (H.returns i x h y).1)
      (fun i x h y => (H.returns i x h y).2.1) (fun i x h y => (H.returns i x h y).2.2)
      hin hn' one_pos hn.1 hn.2 (exp_pos _) hlt ht'
  refine ⟨T,?_,hB,hb',hu'',hF,hA,hν',fun V => ⟨?_,?_,(hV V).1⟩⟩
  · refine ⟨d/n,div_pos hd' (Nat.cast_pos.mpr hn'),?_⟩
    rw [hB,hν']
    exact elapsed_exponential hd.future_invariant H.clocks.1 hd' hde hn'
  · exact k.identify h H hs hv hp hi (fun p => ha.le.trans (ht p).1) hm
      V.phase_invariant.1 hd.fst (hV V).2
  · rw [YoungStructure.Realization.stableMeasure,Measure.snd,Measure.map_map V.measurable measurable_snd]
    exact (hd.snd.comp (hV V).1).map_eq

end Kept
end Product
end SectionAgreement
end Flows.Framework
