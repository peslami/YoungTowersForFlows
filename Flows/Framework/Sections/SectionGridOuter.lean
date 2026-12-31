module

public import Flows.Framework.Sections.SectionGridRims

/-! # Outer grid selection and measurable projections -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K e L : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace CoordinatesMap

/-- Cost of all cells that exceed the loss threshold.
The threshold tests closed cubes. The summation uses disjoint
half-open frames. -/
theorem Density.discard [BorelSpace M] [IsFiniteMeasure (area S)]
    (hu : U.Density L) (hk : 1 ≤ K)
    (hl : 0 < L) (he : 0 < e) {D : ℝ} (hd : 0 < D) {E : Set M} (hm : MeasurableSet E)
    {ι : Type*} [Countable ι] {q : ι → Space d}
    (hp : Pairwise (fun i j => Disjoint (frame (q i) e) (frame (q j) e)))
    (ht : ∀ i, cube (q i) e ⊆ U.target)
    (hbad : ∀ i, D ≤ (area S).real (U.onSection (cube (q i) e) ∩ E)) :
    area S (⋃ i, U.onSection (frame (q i) e)) ≤ ENNReal.ofReal (L*e^(2*d)/D) * area S E := by
  let B := fun i => U.onSection (frame (q i) e)
  let T := L*e^(2*d)/D
  have hn : 0 ≤ T := by unfold T; positivity
  have hf (i : ι) : area S (B i) ≤ ENNReal.ofReal T * area S (B i ∩ E) := by
    have h₁ := (hu _ ((frame_subset _ _).trans (ht i)) (frame_measurable _ _)).2
    rw [frame_volume _ he.le] at h₁
    have h₂ := hbad i
    rw [measureReal_def,hu.faces (ht i) E] at h₂
    have h : (area S).real (B i) ≤ T * (area S).real (B i ∩ E) :=
      h₁.trans ((div_mul_cancel₀ _ hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left h₂ hn))
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul hn,ofReal_measureReal,ofReal_measureReal] at h'
  have hdis : Pairwise (fun i j => Disjoint (B i ∩ E) (B j ∩ E)) :=
    fun _ _ h => disjoint_left.mpr fun _ hi hj => disjoint_left.mp (hp h) hi.1.2 hj.1.2
  have hmeas (i : ι) : MeasurableSet (B i ∩ E) :=
    (readable hk (frame_measurable _ _)).inter hm
  refine (measure_iUnion_le B).trans ((tsum_le_tsum hf).trans ?_)
  rw [ENNReal.tsum_mul_left,← measure_iUnion hdis hmeas]
  exact mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_right)) _

end CoordinatesMap

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K e L : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace Region

variable {A : Region S} {κ δ b ε : ℝ} {E : Set M}

/-- Cell selection at one fixed size.
The two geometric tests are stated for the working block. They may be
obtained by restricting the original block to a product of cylinders. -/
theorem select_fixed [BorelSpace M] [IsFiniteMeasure (area S)]
    (hS : admissible S ⊆ carrier S) (hd : 0 < d)
    (hk : 1 ≤ K) (hl : 0 < L) (hu : U.Density L) (hU : A.Q ⊆ U.domain)
    (he : 0 < e) (hδ : 0 < δ) (hb : 0 < b)
    (hmargin : ∀ x ∈ A.Q, Metric.ball (U.coord x) (2*d*e) ⊆ U.target)
    (hm : MeasurableSet E)
    (hfill : ∀ x ∈ A.Q \ E, ∀ y ∈ admissible S ∩ U.domain, y ∉ E → dist x y ≤ K*d*e → y ∈ A.Q)
    (hsmall : ∀ p, cube p e ⊆ U.target → (∃ x ∈ A.Q \ E, U.coord x ∈ cube p e) →
      ∃ f X Y I J, A.Patch U p κ e f X Y I J)
    (hε : (area S A.Q)⁻¹ * (area S E + ENNReal.ofReal
      (L*e^(2*d)/(allowance d L K * (δ^d*b^d))) * area S E) ≤ ENNReal.ofReal ε) :
    Nonempty (A.Selection U κ e L δ b ε) := by
  let D := allowance d L K * (δ^d*b^d)
  have hK := zero_lt_one.trans_le hk
  have hD : 0 < D := by unfold D allowance massLower; positivity
  let P := fun k : Mesh d => originAt e k
  let cost := fun k => (area S).real (U.onSection (cube (P k) e) ∩ E)
  let meets := fun k => ∃ x ∈ A.Q \ E, U.coord x ∈ cube (P k) e
  let G := {k | meets k ∧ cost k ≤ D}
  let B := {k | meets k ∧ D < cost k}
  have ht (k) (h : meets k) : cube (P k) e ⊆ U.target := by
    obtain ⟨x,hx,hi⟩ := h
    intro y hy
    apply hmargin x hx.1
    rw [Metric.mem_ball]
    exact (cube_dist he.le hy hi).trans_lt (by
      rw [mul_assoc]
      exact lt_two_mul_self (by positivity))
  have hloss := hu.discard hk hl he hD hm (q := fun k : B => P k)
    (fun _ _ h => frame_disjoint he (Subtype.val_injective.ne h))
    (fun i => ht i i.property.1) (fun i => i.property.2.le)
  refine ⟨⟨G,fun i => P i,(fun _ _ h => frame_disjoint he (Subtype.val_injective.ne h)),
    (fun i => ht i i.property.1),(fun i => hsmall _ (ht i i.property.1) i.property.1),
    E,hm,?_,(fun i => i.property.2),?_⟩⟩
  · intro i y hy hE hi
    obtain ⟨x,hx,hc⟩ := i.property.1
    apply hfill x hx y hy hE
    have h := (U.bound x ⟨hU hx.1,hS (A.inside hx.1)⟩ y ⟨hy.2,hS hy.1⟩).2
    exact h.trans ((mul_le_mul_of_nonneg_left (cube_dist he.le hc hi) hK.le).trans_eq
      (mul_assoc _ _ _).symm)
  have hp : MeasurableEmbedding A.point :=
    (MeasurableEmbedding.subtype_coe A.measurable).comp A.chart.measurableEmbedding
  rw [mass,smul_apply,smul_eq_mul,hp.comap_apply]
  refine le_trans ?_ hε
  refine mul_le_mul_right ((measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hloss))) _
  rintro x ⟨z,hz,rfl⟩
  by_cases hx : A.point z ∈ E
  · exact Or.inl hx
  have hq : A.point z ∈ A.Q := (A.chart z).property
  obtain ⟨k,hk'⟩ := frame_exists he (U.coord (A.point z))
  have hmeet : meets k := ⟨_,⟨hq,hx⟩,frame_subset _ _ hk'⟩
  have hbad : D < cost k := lt_of_not_ge fun h =>
    hz (⟨k,hmeet,h⟩ : G) hk'
  exact Or.inr (mem_iUnion.mpr ⟨⟨k,hmeet,hbad⟩,⟨hU hq,hS (A.inside hq)⟩,hk'⟩)

end Region

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {C κ e K : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace Region

variable {A : Region S} {H : A.I × A.J → ℝ}

omit [MetricSpace M] in
/-- Discard null fibers. Each retained label belongs to
the actual projection. No measurability of the projections is required. -/
theorem patch_fibers (hq : A.Density H C) {B : Set (A.I × A.J)} (hb : MeasurableSet B) :
    ∃ I J, MeasurableSet I ∧ MeasurableSet J ∧ I ⊆ Prod.fst '' B ∧ J ⊆ Prod.snd '' B ∧
      ∀ᵐ z ∂A.mass, z ∈ B → z ∈ I ×ˢ J := by
  obtain ⟨hf,hg,_,_,hm⟩ := hq
  let : IsFiniteMeasure A.first := ⟨hf.trans_lt ENNReal.one_lt_top⟩
  let : IsFiniteMeasure A.second := ⟨hg.trans_lt ENNReal.one_lt_top⟩
  let I := {x | 0 < A.second (Prod.mk x ⁻¹' B)}
  let J := {y | 0 < A.first ((fun x => (x,y)) ⁻¹' B)}
  have hi : MeasurableSet I := measurableSet_lt measurable_const (measurable_measure_prodMk_left hb)
  have hj : MeasurableSet J := measurableSet_lt measurable_const (measurable_measure_prodMk_right hb)
  refine ⟨I,J,hi,hj,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero (show A.second (Prod.mk x ⁻¹' B) ≠ 0 from
      ne_of_gt hx)
    exact ⟨(x,y),hy,rfl⟩
  · intro y hy
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (show A.first ((fun x => (x,y)) ⁻¹' B) ≠ 0 from
      ne_of_gt hy)
    exact ⟨(x,y),hx,rfl⟩
  rw [hm]
  apply Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _)
  have ha : ∀ᵐ z ∂A.first.prod A.second, z ∈ B → z.1 ∈ I := by
    have hm' : MeasurableSet {z : A.I × A.J | z ∈ B → z.1 ∈ I} := by
      simp only [imp_iff_not_or]
      exact hb.compl.union (measurable_fst hi)
    apply (Measure.ae_prod_iff_ae_ae hm').mpr
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ I
    · exact ae_of_all _ fun _ _ => hx
    have hz : A.second (Prod.mk x ⁻¹' B) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx)
    filter_upwards [show ∀ᵐ y ∂A.second, (x,y) ∉ B by simpa [ae_iff,Set.preimage] using hz] with y hy
    exact fun h => (hy h).elim
  have hb' : ∀ᵐ z ∂A.first.prod A.second, z ∈ B → z.2 ∈ J := by
    have hm' : MeasurableSet {z : A.I × A.J | z ∈ B → z.2 ∈ J} := by
      simp only [imp_iff_not_or]
      exact hb.compl.union (measurable_snd hj)
    apply (Measure.ae_prod_iff_ae_ae hm').mpr
    apply (Measure.ae_ae_comm (p := fun x y => (x,y) ∈ B → y ∈ J) hm').mpr
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ J
    · exact ae_of_all _ fun _ _ => hy
    have hz : A.first ((fun x => (x,y)) ⁻¹' B) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hy)
    filter_upwards [show ∀ᵐ x ∂A.first, (x,y) ∉ B by simpa [ae_iff,Set.preimage] using hz] with x hx
    exact fun h => (hx h).elim
  filter_upwards [ha,hb'] with z hz hw
  exact fun h => ⟨hz h,hw h⟩


variable [BorelSpace M]
/-- Reading the chart.
The continuous function on the section is composed with the measurable
equivalence from the label product to the block. -/
theorem read_chart (hS : admissible S ⊆ carrier S) (hk : 1 ≤ K) (hU : A.Q ⊆ U.domain) :
    Measurable (fun z => U.coord (A.point z)) := by
  let g := fun x : A.Q => U.coord x.val
  have hg : LipschitzWith ⟨K,zero_le_one.trans hk⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    exact fun x y => (U.bound x ⟨hU x.property,hS (A.inside x.property)⟩
      y ⟨hU y.property,hS (A.inside y.property)⟩).1
  exact hg.continuous.measurable.comp A.chart.measurable

/-- Measurability of the full patch. -/
theorem measurable_patch (hS : admissible S ⊆ carrier S) (hk : 1 ≤ K) (hU : A.Q ⊆ U.domain)
    (p : Space d) (e : ℝ) : MeasurableSet (A.patch U p e) := by
  apply read_chart hS hk hU
  unfold cube
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst |>.measurable measurableSet_Icc).inter
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd |>.measurable measurableSet_Icc)

end Region

end Flows.Framework.SectionGrid
end

open Set Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K e L : ℝ} {U : CoordinatesMap d S K} {p : Space d}

namespace Region

/-- Tests for the outer grid.
The coordinate and circuit estimates only need to hold on measurable
rectangles covering the patch up to a null set. The threshold for the
membership test accommodates the whole cube. -/
def LocalGeometry (A : Region S) (U : CoordinatesMap d S K) (κ a C : ℝ) : Prop :=
  A.Q ⊆ U.domain ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
    ∃ E : Set M, MeasurableSet E ∧ area S E ≤ ENNReal.ofReal (C * e^a) ∧
      (∀ x ∈ A.Q \ E, ∀ y ∈ admissible S ∩ U.domain, y ∉ E → dist x y ≤ K*d*e → y ∈ A.Q) ∧
      ∀ p, cube p e ⊆ U.target → (∃ x ∈ A.Q \ E, U.coord x ∈ cube p e) →
        ∃ f X Y I J, A.Patch U p κ e f X Y I J

end Region

end Flows.Framework.SectionGrid
end
