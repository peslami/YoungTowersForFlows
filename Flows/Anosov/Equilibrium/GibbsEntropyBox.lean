module

public import Flows.Anosov.Equilibrium.GibbsEntropyLeaf

/-! # The mass of a set projected onto the central unstable arc -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}

/-- Upper transverse density bound.
Keep the original two arc measures, before any normalization. -/
theorem PlaqueProduct.horizontal_bound (B : PlaqueProduct μ U) :
    ∃ C > 0, ∀ I ⊆ labels U, MeasurableSet I →
      B.m.real (I ×ˢ labels U) ≤ C * B.first.real I := by
  let _ := B.finite
  let _ := B.horizontal
  let _ := B.vertical
  obtain ⟨φ,α,K,P,c,β,a,C,T,R,p,q,z,s,hφ,hα,hc,H,he⟩ := B.formula
  obtain ⟨η,hη,h⟩ := transverse_weight (U := labels U ×ˢ labels U) A hφ hα H.exponent H.rate
  have hw := h P c hc p q z s C T R H
  have hm : MeasurableSet (labels U) := isClosed_closedBall.measurableSet
  obtain ⟨d,D,hd⟩ := hw.density hη.1 hm hm he
  have hD := hd.upper
  refine ⟨D * B.second.real (labels U) + 1,by positivity,?_⟩
  intro I hi hi'
  refine (hd.rectangle hi Subset.rfl hi' hm).2.trans ?_
  rw [mul_comm (B.first.real I),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) measureReal_nonneg

/-- Lifting a transverse bound to a box.
Integrate over the full stable and height intervals in the outer box.
No measurability of the projection of the given set is needed. -/
theorem PlaqueProduct.core_bound (B : PlaqueProduct μ U) :
    ∃ C > 0, ∀ I ⊆ labels U, MeasurableSet I → ∀ E ⊆ U.core,
      (∀ x ∈ E, (U.b x).1.1 ∈ I) → μ.real E ≤ C * B.first.real I := by
  let _ := B.finite
  obtain ⟨D,hD,hd⟩ := B.horizontal_bound
  let J := labels U
  have hj : MeasurableSet J := isClosed_closedBall.measurableSet
  have hv : volume J < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  refine ⟨D * (volume.real J+1),by positivity,?_⟩
  intro I hi hm E he hx
  let S : Set Coordinates := (I ×ˢ J) ×ˢ J
  have hs : S ⊆ U.b.target := by
    intro z hz
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le (max_le (hi hz.1.1) hz.1.2) hz.2
  have ht : μ (U.b.symm '' S) = B.m (I ×ˢ J) * volume J := by
    rw [B.box S hs ((hm.prod hj).prod hj)]
    exact Measure.prod_prod _ _
  have hs' : E ⊆ U.b.symm '' S := by
    intro x h
    have hy := he h
    refine ⟨U.b x,?_,U.b.left_inv hy.1⟩
    have hz : U.b x ∈ closedBall 0 (2*U.r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))) hy.2
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq] at hz
    exact ⟨⟨hx x h,(max_le_iff.mp (max_le_iff.mp hz).1).2⟩,(max_le_iff.mp hz).2⟩
  have hh := (measure_mono hs').trans_eq ht
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) hv.ne) hh
  rw [ENNReal.toReal_mul] at hh'
  refine hh'.trans ?_
  rw [mul_right_comm D]
  exact mul_le_mul (hd I hi hm) (le_add_of_nonneg_right one_pos.le) measureReal_nonneg
    (mul_nonneg hD.le measureReal_nonneg)

/-- Projection onto a single strong unstable arc.
The projected arclength set may be replaced by any Borel superset. -/
theorem PlaqueProduct.arc_bound (B : PlaqueProduct μ U)
    {p : ℝ → ℝ} {l L : ℝ} {ν : Measure ℝ} (hp : LabelArc p (labels U) l L)
    (he : B.first = projected p (labels U) ν) :
    ∃ C > 0, ∀ E ⊆ U.core, ∀ Z : Set ℝ, MeasurableSet Z → ν Z ≠ ⊤ →
      (∀ x ∈ E, p (U.b x).1.1 ∈ Z) → μ.real E ≤ C * ν.real Z := by
  obtain ⟨C,hC,h⟩ := B.core_bound
  refine ⟨C,hC,?_⟩
  intro E hs Z hz hf hx
  let I := labels U ∩ p ⁻¹' Z
  have hm : MeasurableSet I := by
    have heq : I = (Subtype.val : labels U → ℝ) '' ((labels U).domRestrict p ⁻¹' Z) := by
      ext x
      simp [I,Set.domRestrict,and_comm]
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hp.compact.measurableSet).measurableSet_image.mpr
      (hp.embedding.2.measurable hz)
  have hi : ∀ x ∈ E, (U.b x).1.1 ∈ I := by
    intro x h'
    have hn : U.b x ∈ closedBall 0 (2*U.r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))) (hs h').2
    exact ⟨(outer_labels U hn).1,hx x h'⟩
  refine (h I inter_subset_left hm E hs hi).trans ?_
  rw [he,measureReal_def,hp.projected_apply ν hm]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply ENNReal.toReal_mono hf
  apply measure_mono
  rintro _ ⟨x,hx',rfl⟩
  exact hx'.1.2

end Flows.Anosov.Equilibrium
