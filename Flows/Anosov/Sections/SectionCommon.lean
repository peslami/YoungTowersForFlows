module

public import Flows.Anosov.Sections.SectionRectangleLaw
public import Flows.Anosov.Sections.SectionIntervalSupport

/-! # Common Hölder exponent and first-return clocks -/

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

/-- Common power on the unit interval. -/
theorem power {u α γ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : 0 < α) (hg : γ ≤ α) : u ^ α ≤ u ^ γ :=
  rpow_le_rpow_of_exponent_ge_of_imp hu hu' hg (fun _ h => (ha.ne' h).elim)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Density estimates on the normalized rectangle. -/
theorem weight_bounds (hβ : 0 < β)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1) :
    let f := fun p : Q.origins.I × Q.origins.J =>
      B.W (p.1,p.2) / m.real (Q.origins.I ×ˢ Q.origins.J)
    ∃ l u D : ℝ, 0 < l ∧ 0 ≤ D ∧ (∀ p, l ≤ f p) ∧ (∀ p, f p ≤ u) ∧
      ∀ x z y, |f (x,y) - f (z,y)| ≤ D * dist x z ^ min β ζ := by
  intro f
  obtain ⟨l,u,D,hl,_,hD,hb,hd⟩ := B.weight
  have hp := B.pos
  refine ⟨_,_,_,div_pos hl hp,div_nonneg hD hp.le,
    fun p => div_le_div_of_nonneg_right (hb _ ⟨p.1.property,p.2.property⟩).1 hp.le,
    fun p => div_le_div_of_nonneg_right (hb _ ⟨p.1.property,p.2.property⟩).2 hp.le,?_⟩
  intro x z y
  have h := hd (x.val,y.val) ⟨x.property,y.property⟩ (z.val,y.val) ⟨z.property,y.property⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  unfold f
  rw [← sub_div,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (power dist_nonneg (hx x z) hβ (min_le_left _ _)) hD)) hp.le

omit [MeasurableSpace M] [BorelSpace M] in
/-- Full support on the future interval. -/
theorem full (hn : (interior Q.origins.I).Nonempty) :
    B.ξ.IsOpenPosMeasure := by
  constructor
  rintro W hW ⟨x,hx⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hW x hx
  exact ((interval_support B.bounds Q.origins.first hn B.first x hr).trans_le
    (measure_mono hs)).ne'

include H

/-- Shift estimate at the common exponent. -/
theorem regular (β : ℝ) (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (x z : Q.origins.I) (y : Q.origins.J) :
    |(Q.data c).shift x y - (Q.data c).shift z y| ≤ K * dist x z ^ min β ζ := by
  have h := H.shift (x.val,y.val) ⟨x.property,y.property⟩ (z.val,y.val) ⟨z.property,y.property⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  obtain ⟨_,_,_,hz,_,hk,_⟩ := H.bounds
  exact h.trans (mul_le_mul_of_nonneg_left
    (power dist_nonneg (hx x z) hz (min_le_right _ _)) hk.le)

/-- The same return count at the common exponent. -/
theorem reduce (β : ℝ) (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (D : PartialReturn Q.origins.I) (he : D.c = c) :
    TimeEstimates A.borelFlow
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oS p.1 p.2)
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oU p.1 p.2)
      D ρ (min β ζ) C := by
  have h := H.observations D he
  obtain ⟨_,_,_,hz,_,_,hC⟩ := H.bounds
  exact ⟨h.stable,fun g hg x z y t ht => (h.unstable g hg x z y t ht).trans
    (mul_le_mul_of_nonneg_left (power dist_nonneg (hx x z) hz (min_le_right _ _)) hC.le),
    fun g hg x y s a ha => (h.shift g hg x y s a ha).trans
      (mul_le_mul_of_nonneg_left (power (abs_nonneg _) ha hz (min_le_right _ _)) hC.le)⟩

/-- Single-letter departures. -/
theorem one_lower (x : Q.origins.I) (hx : x ∈ ⋃ w, blockStrip Q.next Q.strip 1 w) :
    c ≤ elapsed Q.next (Q.data c).timeS 1 x := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  simp only [blockStrip,List.ofFn_succ,List.ofFn_zero,wordStrip,List.length_nil,
    Function.iterate_zero, preimage_id,inter_univ] at hw
  simpa only [elapsed,add_zero] using H.lower x (mem_iUnion.mpr ⟨w 0,hw⟩)

/-- Single-letter unstable time. -/
theorem one_past (w : Fin 1 → Q.Index) (y : Q.origins.J) :
    c ≤ (Q.data c).wordTime (List.ofFn w) y := by
  simp only [List.ofFn_succ,List.ofFn_zero,BranchData.wordTime,zero_add]
  exact ((H.clocks (Q.branch (w 0))).2.2.2.2 _ Q.origins.ha _ y.property).2.1.le

end UniformReturns
end Records.PlaqueDomain
end Flows.Anosov
