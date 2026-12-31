module

public import Flows.Anosov.Equilibrium.GibbsUniqueLeaf

/-! # Lifting a small arclength interval through a product box -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}

/-- Lower transverse density bound.
The density is bounded from below on the entire outer square. -/
theorem PlaqueProduct.horizontal_lower (B : PlaqueProduct μ U) :
    ∃ C > 0, ∀ I ⊆ labels U, MeasurableSet I → ∀ J ⊆ labels U, MeasurableSet J →
      C * (B.first.real I * B.second.real J) ≤ B.m.real (I ×ˢ J) := by
  let _ := B.finite
  let _ := B.horizontal
  let _ := B.vertical
  obtain ⟨φ,α,K,P,c,β,a,C,T,R,p,q,z,s,hφ,hα,hc,H,he⟩ := B.formula
  obtain ⟨η,hη,h⟩ := transverse_weight (U := labels U ×ˢ labels U) A hφ hα H.exponent H.rate
  have hw := h P c hc p q z s C T R H
  have hm : MeasurableSet (labels U) := isClosed_closedBall.measurableSet
  obtain ⟨d,D,hd⟩ := hw.density hη.1 hm hm he
  exact ⟨d,hd.lower,fun _ hi hi' _ hj hj' => (hd.rectangle hi hj hi' hj').1⟩

/-- Mass above a small arclength set.
Fix a neighborhood of the chart center. Integrate over fixed open intervals
in the stable label and in height, retaining only the indicated unstable labels. -/
theorem PlaqueProduct.arc_lower [IsFiniteMeasure μ] (B : PlaqueProduct μ U)
    {f : ℝ → ℝ} {l L : ℝ} {ν : Measure ℝ} (hf : LabelArc f (labels U) l L)
    (he : B.first = projected f (labels U) ν) {z : M} (hz : z ∈ U.b.source)
    (h₀ : U.b z = 0) {W : Set M} (ho : IsOpen W) (hw : z ∈ W) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ Z : Set ℝ, MeasurableSet Z → Z ⊆ ball (f 0) d →
      ν Z ≠ ⊤ ∧ ∀ E : Set M, (∀ y ∈ W, f (U.b y).1.1 ∈ Z → y ∈ E) →
        C * ν.real Z ≤ μ.real E := by
  let _ := B.horizontal
  obtain ⟨c,hc,hb⟩ := B.horizontal_lower
  have hn : U.b.symm ⁻¹' W ∈ 𝓝 (0 : Coordinates) := by
    rw [← h₀]
    apply (U.b.symm.continuousAt (U.b.map_source hz)).preimage_mem_nhds
    rw [U.b.left_inv hz]
    exact ho.mem_nhds hw
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hn
  let a := min ε (2*U.r)
  have ha : 0 < a := lt_min hε (by linarith [U.pos])
  have h₁ : Icc (-a) a ⊆ labels U := by
    intro x hx
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx).trans (min_le_right _ _)
  let J := Ioo (-a) a
  have hj : J ⊆ labels U := Ioo_subset_Icc_self.trans h₁
  have ha' : -a < a := by linarith
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := B.right
  have hj' : 0 < B.second.real J :=
    (h J J ordConnected_Ioo ordConnected_Ioo Subset.rfl hj
      ⟨0,by rw [show interior J = J from isOpen_Ioo.interior_eq]; exact ⟨neg_lt_zero.mpr ha,ha⟩⟩).1
  have hv : 0 < volume.real J := by
    rw [show J = Ioo (-a) a from rfl,Real.volume_real_Ioo_of_le ha'.le]
    exact sub_pos.mpr ha'
  obtain ⟨d,hd,hi⟩ := Metric.mem_nhds_iff.mp (arclength_neighborhood hf ha h₁)
  refine ⟨d,c * B.second.real J * volume.real J,hd,by positivity,?_⟩
  intro Z hm ht
  let I := J ∩ f ⁻¹' Z
  have hm' : MeasurableSet I := by
    have hi' : I = J ∩ (Subtype.val : labels U → ℝ) '' ((labels U).domRestrict f ⁻¹' Z) := by
      ext x
      simp [I,Set.domRestrict]
      exact fun hx => fun _ => hj hx
    rw [hi']
    exact measurableSet_Ioo.inter
      ((MeasurableEmbedding.subtype_coe hf.compact.measurableSet).measurableSet_image.mpr
        (hf.embedding.2.measurable hm))
  have hi' : I ⊆ labels U := inter_subset_left.trans hj
  have heq : B.first I = ν Z := by
    rw [he,hf.projected_apply ν hm',inter_eq_self_of_subset_left hi']
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    intro hx
    obtain ⟨y,hy,rfl⟩ := hi (ht hx)
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  refine ⟨heq ▸ measure_ne_top B.first I,?_⟩
  intro E hE
  let S : Set Coordinates := (I ×ˢ J) ×ˢ J
  have hS : S ⊆ U.b.target := by
    intro x hx
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le (max_le (hi' hx.1.1) (hj hx.1.2)) (hj hx.2)
  have hS' : U.b.symm '' S ⊆ E := by
    rintro _ ⟨x,hx,rfl⟩
    apply hE
    · apply hs
      rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
      have hn' : ∀ y ∈ J, dist y 0 < ε := fun y hy => by
        rw [Real.dist_eq,sub_zero]
        exact (abs_lt.mpr hy).trans_le (min_le_left _ _)
      exact max_lt (max_lt (hn' _ hx.1.1.1) (hn' _ hx.1.2)) (hn' _ hx.2)
    rw [U.b.right_inv (hS hx)]
    exact hx.1.1.2
  refine le_trans ?_ (measureReal_mono hS')
  change _ ≤ (μ (U.b.symm '' S)).toReal
  rw [B.box S hS ((hm'.prod measurableSet_Ioo).prod measurableSet_Ioo)]
  change _ ≤ (B.m.prod volume).real ((I ×ˢ J) ×ˢ J)
  rw [measureReal_prod_prod,show ν.real Z = B.first.real I from congrArg ENNReal.toReal heq.symm]
  refine le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_right (hb I hi' hm' J hj measurableSet_Ioo) hv.le)

end Flows.Anosov.Equilibrium
