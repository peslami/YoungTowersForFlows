module

public import Flows.Anosov.Sections.SectionWhole

/-! # The Borel coordinates of a first-return rectangle -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}

/-- Compact coordinates. -/
theorem coordinate (I : Set ℝ) (hi : IsCompact I)
    (h : ∀ x y : I, dist x y ≤ 1) : BorelCoordinate I := by
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp hi
  refine ⟨inferInstance,inferInstance,?_,h⟩
  let _ : MeasurableSpace (UniformSpace.Completion I) := borel _
  let _ : BorelSpace (UniformSpace.Completion I) := ⟨rfl⟩
  exact (isCompact_range (UniformSpace.Completion.continuous_coe I)).measurableSet

/-- Both origins and the bounded shift. -/
theorem coordinates :
    Measurable (fun w : Q.origins.I × Q.origins.J => Q.origins.oS w.1 w.2) ∧
    Measurable (fun w : Q.origins.I × Q.origins.J => Q.origins.oU w.1 w.2) ∧
    Measurable (fun w : Q.origins.I × Q.origins.J => Q.origins.D w.1 w.2) ∧
    ∃ L : ℝ, ∀ (x : Q.origins.I) (y : Q.origins.J), |Q.origins.D x y| ≤ L := by
  have hc := Q.first.prod Q.second
  obtain ⟨hs,hu⟩ := Q.origins.origin_continuity hc
  obtain ⟨ha,hb,_⟩ := Q.origins.borel_origins hc
  have hd : ContinuousOn (fun w : ℝ × ℝ => Q.origins.D w.1 w.2)
      (Q.origins.I ×ˢ Q.origins.J) := by
    refine (ha.sub hb).congr ?_
    intro w _
    change _ = Q.origins.s w.1 w.2 - Q.origins.u w.1 w.2
    unfold Heights.s Heights.u Heights.D
    rw [Circulation.Form.difference,add_sub_cancel_left]
  let f := fun w : Q.origins.I × Q.origins.J => (w.1.val,w.2.val)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hm : ∀ w, f w ∈ Q.origins.I ×ˢ Q.origins.J := fun w => ⟨w.1.property,w.2.property⟩
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hd
  exact ⟨(hs.comp_continuous hf hm).measurable,(hu.comp_continuous hf hm).measurable,
    (hd.comp_continuous hf hm).measurable,L,fun x y => by
      simpa only [Real.norm_eq_abs] using hL (x.val,y.val) (hm (x,y))⟩

/-- Index of a full strip. -/
abbrev Index := ↥(A.returnStrips U.b Q.origins.I Q.origins.J)

/-- One branch on each strip. -/
def branch (i : Q.Index) : A.ReturnBranch U.b Q.origins.I Q.origins.J i.val :=
  Classical.choice i.property

/-- The strip in the future coordinate. -/
def strip (i : Q.Index) : Set Q.origins.I := Subtype.val ⁻¹' i.val

/-- Geometric branch data. -/
def data (c : ℝ) : BranchData Q.origins.I Q.origins.J Q.Index where
  shift x y := Q.origins.D x y
  inverse i z := ⟨(Q.branch i).B z, interior_subset ((Q.branch i).inside z.property)⟩
  stable i y := ⟨(Q.branch i).Y y, interior_subset ((Q.branch i).across y.property)⟩
  timeS x := Q.origins.futureTime c x
  timeU i y := Q.origins.pastTime c (Q.branch i) y

omit [MeasurableSpace M] [BorelSpace M] in
/-- Range of the horizontal inverse. -/
theorem inverse_range (c : ℝ) (i : Q.Index) :
    range ((Q.data c).inverse i) = Q.strip i := by
  ext x
  change _ ↔ x.val ∈ i.val
  rw [← (Q.branch i).image]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  rintro ⟨z,hz,e⟩
  exact ⟨⟨z,hz⟩,Subtype.ext e⟩

/-- The future return.
Outside the union of the strips the future stays fixed. -/
def next (x : Q.origins.I) : Q.origins.I := by
  classical
  exact if h : ∃ z, ∃ i, (Q.data 0).inverse i z = x then h.choose else x

variable {Q} (H : Q.UniformReturns m c ρ ζ K C)
include H

/-- A right inverse on each strip. -/
theorem UniformReturns.right (i : Q.Index) (z : Q.origins.I) :
    Q.next ((Q.data c).inverse i z) = z := by
  classical
  have hx : ∃ w, ∃ j, (Q.data 0).inverse j w = (Q.data c).inverse i z := ⟨z,i,rfl⟩
  rw [next,dite_eq_left hx]
  obtain ⟨j,hj⟩ := hx.choose_spec
  have hji : j = i := by
    by_contra hn
    have hd := H.strips.disjoint j.property i.property (fun h => hn (Subtype.ext h))
    have ha : (Q.data c).inverse i z ∈ Q.strip j := by
      rw [← Q.inverse_range 0 j]
      exact ⟨_,hj⟩
    have hb : (Q.data c).inverse i z ∈ Q.strip i := by
      rw [← Q.inverse_range c i]
      exact ⟨z,rfl⟩
    exact Set.disjoint_left.mp hd ha hb
  subst j
  obtain ⟨F,hF⟩ := H.strips.onto (Q.branch i)
  have hinj : Set.InjOn (Q.branch i).B Q.origins.I := by
    intro x hx y hy hxy
    obtain ⟨a,ha⟩ := F.surjective ⟨x,hx⟩
    obtain ⟨b,hb⟩ := F.surjective ⟨y,hy⟩
    have he : a = b := Subtype.ext (by rw [← hF a,← hF b,ha,hb]; exact hxy)
    exact congrArg Subtype.val (ha.symm.trans ((congrArg F he).trans hb))
  exact Subtype.ext (hinj hx.choose.property z.property (congrArg Subtype.val hj))

/-- A left inverse at each point in the strip. -/
theorem UniformReturns.left (i : Q.Index) (x : Q.origins.I) (hx : x ∈ Q.strip i) :
    (Q.data c).inverse i (Q.next x) = x := by
  rw [← Q.inverse_range c i] at hx
  obtain ⟨z,rfl⟩ := hx
  rw [H.right]

/-- A common lower bound on defined departures. -/
theorem UniformReturns.lower (x : Q.origins.I) (hx : x ∈ ⋃ i, Q.strip i) :
    c ≤ (Q.data c).timeS x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [← Q.inverse_range c i] at hi
  obtain ⟨z,rfl⟩ := hi
  exact ((H.clocks (Q.branch i)).2.2.2.2 _ z.property _ Q.origins.hd).1.le

/-- Return up to the first omitted departure. -/
def UniformReturns.partialReturn : PartialReturn Q.origins.I :=
  ⟨Q.next,(Q.data c).timeS,⋃ i, Q.strip i,c,H.bounds.1,H.lower⟩

/-- Elapsed-time estimates with the first-return count. -/
theorem UniformReturns.estimates :
    TimeEstimates A.borelFlow
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oS p.1 p.2)
      (fun p : Q.origins.I × Q.origins.J => Q.origins.oU p.1 p.2)
      H.partialReturn ρ ζ C :=
  H.observations _ rfl

/-- For Lemma 16.2. Evaluation at the departing future. -/
theorem UniformReturns.identities (i : Q.Index) (x : Q.origins.I)
    (hx : x ∈ Q.strip i) (y : Q.origins.J) :
    let B := Q.data c
    A.act (B.timeS x) (Q.origins.oS x y) =
      Q.origins.oS (Q.next x) (B.stable i y) ∧
    A.act (B.timeU i y) (Q.origins.oU x y) =
      Q.origins.oU (Q.next x) (B.stable i y) ∧
    B.timeS x = B.timeU i y + B.shift (Q.next x) (B.stable i y) - B.shift x y := by
  rw [← Q.inverse_range c i] at hx
  obtain ⟨z,rfl⟩ := hx
  dsimp only
  rw [H.right]
  exact ((H.clocks (Q.branch i)).2.2.2.2 _ z.property _ y.property).2.2

end Records.PlaqueDomain
end Flows.Anosov
