module

public import Flows.Anosov.Arcs.ArcClosedProduct
public import Flows.Anosov.Sections.SectionArcBounds

/-! # Time displacement and stable contraction on compact rectangles -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow Visits Transverse Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A}

/-- Comparison with the strong stable origins.
Both points are translated by the same bounded time after applying
the strong stable contraction estimate. -/
theorem motion_estimates (Q : PlaqueDomain U) :
    let R := Q.origins
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x ∈ R.I, ∀ z ∈ R.I, ∀ y ∈ R.J,
      ∀ t : ℝ, 0 ≤ t → dist (A.act (-t) (R.oU x y)) (A.act (-t) (R.oU z y)) ≤
        K * exp (-c*t) * |x-z|) ∧
    ∃ D : ℝ × ℝ → ℝ, EqOn D (Function.uncurry R.D) (R.I ×ˢ R.J) ∧
    ∃ K η c : ℝ, 0 < K ∧ η ∈ Ioc (0 : ℝ) 1 ∧ 0 < c ∧ HolderControl D η K ∧
    ∀ x ∈ R.I, ∀ y ∈ R.J, ∀ v ∈ R.J, ∀ t : ℝ, 0 ≤ t →
      dist (A.act (t + D (x,y) - D (x,v)) (R.oU x y)) (A.act t (R.oU x v)) ≤
        K * exp (-c*t) := by
  intro R
  have hs := Q.first.prod Q.second
  obtain ⟨α,ha,h⟩ := Heights.holder A
  obtain ⟨B,hB,hb⟩ := h R hs
  obtain ⟨D,L,hD,he⟩ := extend_labels (f := Function.uncurry R.D)
    Q.first Q.second R.first R.second ⟨R.a,R.ha⟩ ⟨R.d,R.hd⟩ ha hB.le hb
  have hL := hD.nonneg
  have hd {x y : ℝ} (hx : x ∈ R.I) (hy : y ∈ R.J) : |R.D x y| ≤ L := by
    have hu := hD.bound (x,y)
    rw [he (show (x,y) ∈ R.I ×ˢ R.J from ⟨hx,hy⟩)] at hu
    simpa using hu
  obtain ⟨η,J,hη,hJ,hj⟩ := holder_origin R hs
  obtain ⟨f,T,hf,hu⟩ := extend_labels (f := Function.uncurry R.u)
    Q.first Q.second R.first R.second ⟨R.a,R.ha⟩ ⟨R.d,R.hd⟩ hη hJ.le hj
  have hbound : ∀ w ∈ R.I ×ˢ R.J, |R.s w.1 w.2| ≤ T+L ∧ |R.u w.1 w.2| ≤ T+L := by
    intro z hz
    have hy := hf.bound z
    rw [hu hz, Real.norm_eq_abs] at hy
    have hw : R.s z.1 z.2 = R.u z.1 z.2 + R.D z.1 z.2 := Circulation.Form.difference _ _ _ _ _ _
    rw [hw]
    exact ⟨(abs_add_le _ _).trans (add_le_add hy (hd hz.1 hz.2)),
      hy.trans (le_add_of_nonneg_right hL)⟩
  obtain ⟨S,K,c,hS,hK,hc,hc'⟩ := Q.contraction hbound
  obtain ⟨C,hC,hc''⟩ := bounded_times A L
  have h₁ : L ≤ max L (C*S) := le_max_left _ _
  refine ⟨⟨K,c,hK,hc,fun x hx z hz y hy t ht => (hc' t ht x hx y hy).2 z hz⟩,
    D,he,max L (C*S),min α 1,c,lt_max_of_lt_right (by positivity),
    ⟨lt_min ha one_pos,min_le_right _ _⟩,hc,?_,?_⟩
  · exact ⟨hL.trans h₁,fun z => (hD.bound z).trans h₁,fun z w =>
      (hD.variation z w).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))⟩
  intro x hx y hy v hv t ht
  have h₂ : |-(R.D x v)| ≤ L := by rw [abs_neg]; exact hd hx hv
  have hs' := (hc'' _ h₂ _ _).trans (mul_le_mul_of_nonneg_left ((hc' t ht x hx y hy).1 v hv) hC.le)
  change dist (A.act _ (A.act t (R.oS x y))) (A.act _ (A.act t (R.oS x v))) ≤ _ at hs'
  rw [R.origins,R.origins] at hs'
  simp only [A.add,show -R.D x v + (t+R.D x v) = t by ring,
    show -R.D x v + (t+R.D x y) = t + R.D x y - R.D x v by ring] at hs'
  rw [he (show (x,y) ∈ R.I ×ˢ R.J from ⟨hx,hy⟩),he (show (x,v) ∈ R.I ×ˢ R.J from ⟨hx,hv⟩)]
  refine hs'.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end Flows.Anosov.Arcs
