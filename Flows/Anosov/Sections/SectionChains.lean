module

public import Flows.Anosov.Sections.SectionRealization
public import Flows.Anosov.Sections.SectionRecurrence
public import Flows.Framework.Visits.VisitEquivalence
public import Flows.Framework.Visits.VisitFamily

/-! # Visits along successive first returns -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Relative Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
    {β : ℝ} (B : IntervalData m Q.origins.I Q.origins.J β)




/-- A visit in the stable tube.
A visit requires a label in the prescribed future set and occurs
strictly between height zero and the separation time. -/
def InTube (Q : PlaqueDomain U) (c : ℝ) (G : M → ℝ) (Z : Set ℝ) :=
  ∀ p, 0 < G p → ∃ w ∈ Q.origins.I ×ˢ Q.origins.J,
    w.1 ∈ Z ∧ ∃ t ∈ Ioo (0:ℝ) c, p = A.act t (Q.origins.oS w.1 w.2)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A bounded shift to the reference arc. -/
theorem Separated.reference (hs : Q.Separated c)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (x : Q.origins.I) (y : Q.origins.J) :
    ∃ v ∈ labels U, ∃ s : ℝ, |s| ≤ 2 ∧ Q.origins.oS x y =
      strong (outer_origin U) ((x.val,v),s) := by
  refine ⟨y.val, inner_labels U (Q.vertical_inside y.property),Q.origins.D x y,?_,?_⟩
  · obtain ⟨hh,hu⟩ := hs.offsets (x.val,y.val) ⟨x.property,y.property⟩
    have he : Q.origins.s x y = Q.origins.u x y + Q.origins.D x y := by
      unfold Heights.s Heights.u Heights.D
      rw [Circulation.Form.difference]
    rw [show Q.origins.D x y = Q.origins.s x y - Q.origins.u x y by linarith]
    exact (abs_sub _ _).trans (by linarith)
  rw [Q.origins.origins]
  simp only [strong,Heights.oU,Heights.u,h₁,h₂,h₃,outer_origin,disk_origin]

namespace UniformReturns
include H

/-- Visit bound at every past of a defined departure. -/
theorem visit_each (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    {G : M → ℝ} {Z : Set ℝ} (hg : Visit G) (hu : Q.InTube c G Z)
    (x : Q.origins.I) (y : Q.origins.J) (hx : x ∈ ⋃ i, Q.strip i) :
    total A G ((Q.data c).timeS x) (Q.origins.oS x y) ≤ Z.indicator (fun _ => c) x.val := by
  obtain ⟨R⟩ := disk_return (Q.first.prod Q.second) Q.origins.target U.pos (tube Q)
  obtain ⟨hz,hclock⟩ := H.disk_clock hs ht R x y hx
  obtain ⟨hr,hf,he⟩ := R.visits _ hz
  have ho := (Q.origins.first_origins hs.gap hs.offsets (by linarith [H.bounds.1])
    ⟨x.property,y.property⟩ hr hf he).2.1
  unfold Heights.stableTime at ho
  rw [hclock] at ho
  obtain ⟨hi,hgap⟩ := hs.stable H.bounds.1
  have hb := FirstPositive.visit_bound (d := Function.uncurry Q.origins.oS)
    (x := (x.val,y.val)) (P := Q.origins.I ×ˢ Q.origins.J) (t := (Q.data c).timeS x)
    ho ⟨x.property,y.property⟩ hi hgap H.bounds.1 hg (Prod.fst ⁻¹' Z) hu
  by_cases hZ : x.val ∈ Z
  · rw [indicator_of_mem hZ]; exact hb.1
  rw [indicator_of_notMem hZ]
  exact (hb.2 hZ).le

/-- One chain at almost every future.
Intersect the full strip covers over the iterates, then follow
one actual past through all the stable branches. -/
theorem chains (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    {G : M → ℝ} {Z : Set ℝ} (hg : Visit G) (hu : Q.InTube c G Z)
    (hf : MeasurePreserving Q.next B.ξ B.ξ) :
    ∀ᵐ x ∂B.ξ, VisitChain U G Z Subtype.val Q.next (Q.data c).timeS 2 c x := by
  have hcov : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (hf.iterate n).quasiMeasurePreserving.ae hcov]
    with x hx
  have step (n : ℕ) : ∃ i : Q.Index, Q.next^[n] x ∈ Q.strip i := mem_iUnion.mp (hx n)
  choose i hi using step
  let y : ℕ → Q.origins.J := Nat.rec (motive := fun _ => ↥Q.origins.J) ⟨_,Q.origins.hd⟩
    (fun n v => (Q.data c).stable (i n) v)
  refine ⟨fun n => Q.origins.oS (Q.next^[n] x) (y n).val,?_⟩
  intro n
  dsimp only
  refine ⟨hs.reference h₁ h₂ h₃ (Q.next^[n] x) (y n),?_,
    H.visit_each hs ht hg hu (Q.next^[n] x) (y n) (hx n)⟩
  have hy : y (n+1) = (Q.data c).stable (i n) (y n) := rfl
  rw [Function.iterate_succ_apply',hy]
  exact (H.identities (i n) _ (hi n) (y n)).1.symm

/-- The reference weight controls the first return.
The visit labels and the weights are the ones used for the
displacement estimates. The lower clock bound is needed only
on the full-measure set of departures. -/
theorem recurrence [IsFiniteMeasure m] (hs : Q.Separated c)
    (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (hi : Transverse.InBox μ U.b m) (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hβ : 0 < β)
    {I : ArcCell} {J Z : Set ℝ} {G : M → ℝ} {γ : ℝ → M}
    (hb : BoxVisit U I J Z (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      (secondMarginal m Q.origins.I Q.origins.J Q.origins.J) G a γ)
    (ha : 0 < a) (hu : Q.InTube c G Z) :
    RecurrentWeights B.ξ Q.next (Q.data c).timeS (Subtype.val ⁻¹' Z)
      (fun e => referenceWeight A G a I.closed γ e ∘ Subtype.val) := by
  have hf : MeasurePreserving Q.next B.ξ B.ξ := by
    rw [marginal_eq B]
    exact H.invariant hi hv
  have hc : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
  exact hb.recurrence ha (B.positive hβ).1 B.first hf (time_measurable Q c) H.bounds.1
    (hc.mono H.lower) (by norm_num) H.bounds.1 (H.chains B hs ht h₁ h₂ h₃ hb.visit hu hf)

end UniformReturns
end Records.PlaqueDomain

namespace Records
open Framework.Visits
variable {X : Type} [MeasurableSpace X] {ν : Measure X} {F : X → X}
    {τ : X → ℝ} {Z : Set X} {w : ℝ → X → ℝ}

/-- A common range of exponents.
The closed upper endpoint lies below the threshold for
recurrence and at or below the one for displacements. -/
theorem RecurrentWeights.family (hr : RecurrentWeights ν F τ Z w)
    {e : ℝ} (he : 0 < e) :
    ∃ U : Family F Z ν, U.δ ≤ e ∧ ∀ ε, U.w ε = w ε.val := by
  obtain ⟨_,_,_,C,c,d,hC,hc,hd,hw⟩ := hr
  let δ := min e (d/2)
  have h (ε : Ioc (0:ℝ) δ) := hw ε ε.property.1
    (lt_of_le_of_lt (ε.property.2.trans (min_le_right _ _)) (half_lt_self hd))
  refine ⟨⟨C,c,δ,hC,hc,lt_min he (half_pos hd),fun ε => w ε,
    fun ε => (h ε).1,fun ε => (h ε).2.1,?_,fun ε => (h ε).2.2.2.2⟩,
    min_le_left _ _,fun _ => rfl⟩
  intro ε
  have hn : 0 ≤ᵐ[ν] w ε := ae_of_all _ fun x => zero_le_one.trans ((h ε).2.1 x)
  rw [← ofReal_integral_eq_lintegral_ofReal (h ε).2.2.1 hn]
  exact ENNReal.ofReal_le_ofReal (h ε).2.2.2.1

/-- Exponential frequency of visits. -/
theorem RecurrentWeights.often (hr : RecurrentWeights ν F τ Z w)
    (hf : MeasurePreserving F ν ν) (hu : ν univ = 1) : Often F Z ν := by
  obtain ⟨W,_,_⟩ := hr.family zero_lt_one
  apply (often_iff_weights hf hr.2.1 hu).mpr
  exact ⟨W.C,W.c,W.δ,W.upper_pos,W.decay_pos,W.range_pos,fun e h h' =>
    ⟨_,W.measurable ⟨e,h,h'⟩,W.lower _,W.integral _,W.bounds _⟩⟩

end Records
end Flows.Anosov
