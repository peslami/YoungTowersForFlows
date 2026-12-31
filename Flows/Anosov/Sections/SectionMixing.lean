module

public import Flows.Anosov.Sections.SectionStar
public import Flows.Framework.Criteria.OneBoxMixing
public import Flows.Framework.Sections.SectionVisits

/-! # Mixing on the original flow from a measured visit -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

/-- First returns on both sections.
The times are tested for every branch, every destination future
and every starting past. -/
def FirstClocks (c : ℝ) : Prop :=
  ∀ (i : Q.Index) (z : Q.origins.I) (y : Q.origins.J),
    let x := (Q.data c).inverse i z
    let D := Q.origins.I ×ˢ Q.origins.J
    A.FirstPositive (Function.uncurry Q.origins.oS '' D)
      (Q.origins.oS x y) ((Q.data c).timeS x) ∧
    A.FirstPositive (Function.uncurry Q.origins.oU '' D)
      (Q.origins.oU x y) ((Q.data c).timeU i y)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Exact branch clocks. -/
theorem first_clocks (hc : 0 < c) (hs : Q.Separated c)
    (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε) : Q.FirstClocks c := by
  intro i z y
  obtain ⟨s,hp,he⟩ := (Q.branch i).returns z z.property y y.property
  have hh := Q.origins.read_clocks (Q.branch i) ht (Q.first.prod Q.second)
    hs.gap hs.offsets (by linarith) z.property y.property hp he
  rw [show c+2-2*1 = c by ring] at hh
  have hr := Q.origins.first_origins hs.gap hs.offsets (by linarith)
    ⟨interior_subset ((Q.branch i).inside z.property),y.property⟩
    ⟨z.property,interior_subset ((Q.branch i).across y.property)⟩ hp he
  rw [← hh.1,← hh.2] at hr
  exact ⟨hr.2.1,hr.2.2.2⟩

/-- A first-return structure with single-box displacement.
The return clock and inverse branches are those of the original disk.
All realizations use the same visit set, weights and constants. -/
def FirstReturnStar (μ : Measure M) (c : ℝ) : Prop :=
  letI : MeasurableSpace Q.Index := ⊤
  Q.FirstClocks c ∧ ∃ Y : YoungStructure A.borelFlow Q.origins.I Q.origins.J (Fin 1 → Q.Index),
    Y.ExponentialTail ∧ Y.B = (Q.data c).block Q.next 1 ∧
    Y.b = (fun p => Q.origins.oS p.1 p.2) ∧ Y.u = (fun p => Q.origins.oU p.1 p.2) ∧
    Y.F = Q.next ∧ Y.A = blockStrip Q.next Q.strip 1 ∧
    ∃ (Z : Set Q.origins.I) (W : Framework.Visits.Family Y.F Z Y.ν) (η C b g : ℝ),
      MeasurableSet Z ∧ 0 < Y.ν Z ∧ 0 < η ∧ 0 < C ∧ 0 < b ∧ 0 < g ∧
      ∀ V : Y.Realization, V.phaseMeasure = μ ∧
        F5Star Y.B.shift Y.ν V.stableMeasure Z W.densities η C b g

omit [IsFiniteMeasure μ] in
/-- Mixing for the original measure. -/
theorem FirstReturnStar.rates {Q : PlaqueDomain U} (h : Q.FirstReturnStar μ c)
    (p q : ℝ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate A.borelFlow μ ℝ p q P d ∧
      CorrelationRate A.borelFlow μ ℂ p q (4*P) d := by
  let _ : MeasurableSpace Q.Index := ⊤
  obtain ⟨_,Y,ht,_,_,_,_,_,Z,W,η,C,b,g,hz,hp,hη,_,hb,hg,hV⟩ := h
  obtain ⟨V⟩ := Y.realize
  rw [← (hV V).1]
  exact V.mixing_of_star W hz hp hη hb hg (hV V).2 ht p q hp₀ hp₁ hq₀ hq₁

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)


namespace UniformReturns
include H B

set_option maxHeartbeats 1000000 in
/-- Mixing from a visit in a separated tube.
Both marginal measures are the original normalized interval measures. -/
theorem first_return_star [IsFiniteMeasure m]
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hβ : 0 < β) (hn : (interior Q.origins.I).Nonempty)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    {I : ArcCell} {J Z : Set ℝ} {G : M → ℝ} {γ : ℝ → M}
    (hI : I.closed = Q.origins.I) (hJ : Q.origins.J ⊆ J)
    (hb : BoxVisit U I J Z (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      (secondMarginal m Q.origins.I Q.origins.J Q.origins.J) G a γ)
    (hu : Q.InTube c G Z)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (ha : 0 < a)
    (hd : DeficitBounds U μ (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      Q.origins.I (fun x => strong (outer_origin U) ((x,0),0)) G a T) : Q.FirstReturnStar μ c := by
  let _ : MeasurableSpace Q.Index := ⊤
  obtain ⟨Y,htail,hB,hsb,hub,hf,hA,hν,_,_,hV⟩ :=
    H.realization B hs ht hi hv he hμ hβ hn hx hy hb.visit Z hu h₁ h₂ h₃ ha hd
  have hstable (V : Y.Realization) : V.stableMeasure = B.η := by
    rw [YoungStructure.Realization.stableMeasure,Measure.snd,
      Measure.map_map V.measurable measurable_snd]
    exact (B.snd.comp (hV V).1).map_eq
  have hr := H.recurrence B hs ht h₁ h₂ h₃ hi hv hβ hb ha hu
  obtain ⟨e,_,he',_,hw,_⟩ := hb.controls 0 le_rfl
  have D := hb.displacements
  nth_rw 1 [hI] at D
  have hs' (x z : Q.origins.I) (y v : Q.origins.J) :
      |displacement (Q.data c).shift x z y v| = |(A.coefficients U.b).time x z y v| := by
    rw [Q.origins.TD x.property z.property y.property v.property]
    unfold displacement
    change |Q.origins.D z v - Q.origins.D x v - Q.origins.D z y + Q.origins.D x y| = _
    congr 1
    ring
  have hm := (B.positive hβ).2.1
  let _ : IsFiniteMeasure B.η := ⟨by rw [hm]; simp⟩
  have hm' := B.second.map_eq
  have hu' : secondMarginal m Q.origins.I Q.origins.J Q.origins.J univ = 1 := by
    rw [← hm',Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,hm]
  obtain ⟨W,η,C,b,g,hη,hC,hb',hg,hstar⟩ := D.star Q.first.measurableSet
    Q.second.measurableSet hJ B.first.map_eq hm' hu' hs' he'
    (fun ε h => ⟨(hw ε h).1,(hw ε h).2.2.1,(hw ε h).2.1⟩) hr
  have hz := hb.compact.measurableSet
  let Z' : Set Q.origins.I := Subtype.val ⁻¹' Z
  have aux : ∃ W : Framework.Visits.Family Y.F Z' Y.ν,
      F5Star Y.B.shift Y.ν B.η Z' W.densities η C b g := by
    rw [hf,hν,hB]
    exact ⟨W,hstar⟩
  obtain ⟨W',hW'⟩ := aux
  refine ⟨Q.first_clocks H.bounds.1 hs ht,Y,htail,hB,hsb,hub,hf,hA,Z',W',η,C,b,g,measurable_subtype_coe hz,?_,
    hη,hC,hb',hg,fun V => ⟨(hV V).2,by rwa [hstable V]⟩⟩
  rw [hν]
  have hf' : MeasurePreserving Q.next B.ξ B.ξ := by
    rw [marginal_eq B]
    exact H.invariant hi hv
  have hm₁ := (B.positive hβ).1
  obtain ⟨a',c',K',ha',hc',_,ht'⟩ := hr.often hf' hm₁
  have visits : SectionVisits Q.next B.ξ Z' a' c' K' := ht'
  have : NeZero B.ξ := ⟨fun hh => by simp [hh] at hm₁⟩
  by_contra! hn'
  have H₀ : ∀ᵐ x ∂B.ξ, x ∉ Z' := by
    rw [ae_iff]
    simpa using nonpos_iff_eq_zero.mp hn'
  have avoid : ∀ᵐ x ∂B.ξ, ∀ n : ℕ, Q.next^[n] x ∉ Z' :=
    ae_all_iff.mpr fun n => (hf'.iterate n).quasiMeasurePreserving.ae H₀
  obtain ⟨x,⟨n,hx'⟩,hnot⟩ := ((visits.hit ha' hc').and avoid).exists
  exact hnot n hx'

/-- Rates for a visit in a separated tube. -/
theorem mixing [IsFiniteMeasure m]
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hβ : 0 < β) (hn : (interior Q.origins.I).Nonempty)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    {I : ArcCell} {J Z : Set ℝ} {G : M → ℝ} {γ : ℝ → M}
    (hI : I.closed = Q.origins.I) (hJ : Q.origins.J ⊆ J)
    (hb : BoxVisit U I J Z (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      (secondMarginal m Q.origins.I Q.origins.J Q.origins.J) G a γ)
    (hu : Q.InTube c G Z)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (ha : 0 < a)
    (hd : DeficitBounds U μ (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      Q.origins.I (fun x => strong (outer_origin U) ((x,0),0)) G a T)
    (p q : ℝ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate A.borelFlow μ ℝ p q P d ∧
      CorrelationRate A.borelFlow μ ℂ p q (4*P) d := by
  exact (H.first_return_star B hs ht hi hv he hμ hβ hn hx hy hI hJ hb hu h₁ h₂ h₃ ha hd).rates
    p q hp₀ hp₁ hq₀ hq₁
