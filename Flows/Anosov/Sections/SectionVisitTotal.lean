module

public import Flows.Anosov.Sections.SectionYoung
public import Flows.Anosov.Sections.SectionVisitTube
public import Flows.Anosov.Scales.VisitsDeficitBounds

/-! # Visits and the exponential moment of the first return -/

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


/-- Separation of the two sections.
The same scale controls both displacements from the disk. -/
structure Separated (Q : PlaqueDomain U) (c : ℝ) : Prop where
  gap : A.Excludes (disk U.b '' (Q.origins.I ×ˢ Q.origins.J)) (c + 2)
  offsets : ∀ w ∈ Q.origins.I ×ˢ Q.origins.J,
    |Q.origins.s w.1 w.2| ≤ 1 ∧ |Q.origins.u w.1 w.2| ≤ 1

omit [MeasurableSpace M] [BorelSpace M] in
/-- Separation at stable origins. -/
theorem Separated.stable (hs : Q.Separated c) (hc : 0 < c) :
    let d := Function.uncurry Q.origins.oS
    let P := Q.origins.I ×ˢ Q.origins.J
    InjOn d P ∧ A.Excludes (d '' P) c := by
  intro d P
  have hi : InjOn (disk U.b) P := fun x hx y hy he =>
    congrArg Prod.fst (U.b.symm.injOn (Q.origins.target _ hx) (Q.origins.target _ hy) he)
  have ho : ∀ i ∈ P, ∀ j ∈ P, Q.origins.s i.1 i.2 - Q.origins.s j.1 j.2 ≤ 2 := by
    intro i hi j hj
    linarith only [(abs_le.mp (hs.offsets i hi).1).2,(abs_le.mp (hs.offsets j hj).1).1]
  have hl : (2:ℝ) ≤ c + 2 := by linarith
  refine ⟨hs.gap.shift_injective (g := Function.uncurry Q.origins.s) hi ho hl,?_⟩
  have h := hs.gap.shift (g := Function.uncurry Q.origins.s) hi ho hl
  rw [add_sub_cancel_right] at h
  exact h

namespace UniformReturns
include H

/-- Reading a visit on a single strip.
Use the stable origin over the reference past. -/
theorem visit_total (hs : Q.Separated c) {χ : M → ℝ} (hχ : Visit χ)
    (Z : Set ℝ)
    (hu : ∀ p, 0 < χ p → ∃ w ∈ Q.origins.I ×ˢ Q.origins.J,
      w.1 ∈ Z ∧ ∃ s ∈ Ioo (0:ℝ) c, p = A.act s (Q.origins.oS w.1 w.2))
    (x : Q.origins.I) (hx : x ∈ ⋃ i, Q.strip i) :
    let p := Q.origins.oS x Q.origins.d
    total A χ ((Q.data c).timeS x) p ≤ c ∧
      (x.val ∉ Z → total A χ ((Q.data c).timeS x) p = 0) := by
  obtain ⟨hi,hg⟩ := hs.stable H.bounds.1
  let f := Function.uncurry Q.origins.oS
  let P := Q.origins.I ×ˢ Q.origins.J
  let z := (x.val,Q.origins.d)
  have hz : z ∈ P := ⟨x.property,Q.origins.hd⟩
  have hd := Q.first.prod Q.second
  have hc := (hd.image_of_continuousOn (Q.origins.origin_continuity hd).1).isClosed
  have hl := (hg.afterTime hc H.bounds.1 (mem_image_of_mem f hz)).2
  have hh : f z ∈ A.reaches (f '' P) c := by
    by_contra hn
    have he : (Q.data c).timeS x = 0 := hl.2 hn
    exact (H.bounds.1.trans_le (H.lower x hx)).ne' he
  exact (hl.1 hh).visit_bound hz hi hg H.bounds.1 hχ (Prod.fst ⁻¹' Z) hu

omit [IsFiniteMeasure μ] in
/-- Exponential return moment.
The square integral on the reference plaque pays for twice
the weight exponent. The short tube contributes a fixed factor. -/
theorem exponential_moment (hs : Q.Separated c) {χ : M → ℝ} (hχ : Visit χ)
    (Z : Set ℝ)
    (hu : ∀ p, 0 < χ p → ∃ w ∈ Q.origins.I ×ˢ Q.origins.J,
      w.1 ∈ Z ∧ ∃ s ∈ Ioo (0:ℝ) c, p = A.act s (Q.origins.oS w.1 w.2))
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    (ha : 0 < a)
    (hb : DeficitBounds U μ (firstMarginal m Q.origins.I Q.origins.J Q.origins.I)
      Q.origins.I (fun x => strong (outer_origin U) ((x,0),0)) χ a T) :
    ∃ d > 0, Integrable (fun x => exp (d * (Q.data c).timeS x)) B.ξ := by
  obtain ⟨ε,L,D,hε,_,_,_,hw,_,_⟩ := hb.2.2.2
  let γ := fun x => strong (outer_origin U) ((x,0),0)
  let W := fun x => Visits.weight A χ a ε (γ x) ^ 2
  have ht : (∫⁻ x, W x.val ∂B.ξ) < ∞ := by
    have he := (MeasurableEmbedding.subtype_coe Q.first.measurableSet).lintegral_map
      (μ := B.ξ) (f := W)
    rw [B.first.map_eq] at he
    rw [← he]
    exact (hw ε ⟨hε,le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
  refine ⟨2*ε*a,by positivity,((time_measurable Q c).const_mul _).exp.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (exp_pos _).le)]
  let E := ENNReal.ofReal (exp (2*ε*c))
  have he : E ≠ ∞ := ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt (b := ∫⁻ x, E * W x.val ∂B.ξ) ?_ ?_
  · apply lintegral_mono_ae
    have hc : ∀ᵐ x ∂B.ξ, x ∈ ⋃ i, Q.strip i := by rw [marginal_eq B]; exact H.cover
    filter_upwards [hc] with x hx
    have heq : Q.origins.oS x Q.origins.d = γ x := by
      unfold γ strong
      rw [A.zero]
      simp only [Heights.oS,Heights.oU,Heights.s,Heights.u,h₁,h₂,h₃,
        outer_origin,disk_origin,Circulation.Form.stableOrigin,Circulation.Form.unstableOrigin,
        intervalIntegral.integral_same,sub_zero]
    have hv := (H.visit_total hs hχ Z hu x hx).1
    rw [heq] at hv
    by_cases hf : deficit A χ a (γ x) = ∞
    · have hp : E ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
      simp [W,Visits.weight,hf,hp]
    have hh := at_duration hf (H.bounds.1.trans_le (H.lower x hx)).le
    change ENNReal.ofReal (exp _) ≤ E * W x.val
    unfold E W Visits.weight
    rw [ite_eq_right hf,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_nat_mul,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (show
      a * (Q.data c).timeS x ≤ c + (deficit A χ a (γ x)).toReal by linarith) hε.le]
  rw [lintegral_const_mul' _ _ he]
  exact ENNReal.mul_lt_top he.lt_top ht

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov
