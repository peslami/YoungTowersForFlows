module

public import Flows.Anosov.Sections.SectionHorizontal
public import Flows.Anosov.Sections.SectionSubarc
public import Flows.Anosov.RelativeMotion.RelativeArcScale
public import Flows.Anosov.Visits.VisitsMeasuredBox
public import Flows.Anosov.Visits.VisitsExpandedLabels

/-! # Projected labels and strong heights of unstable segments -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
open Flows.Anosov.Flow Relative Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {γ : ℝ → M} {a c x y : ℝ} {U : Passage.Box A}

/-- The three derivatives of the chart coordinates. -/
theorem arc_derivatives (h : A.UnstableSegment γ a c) (hb : A.Adapted b)
    (hx : x ∈ Icc a c) (hp : γ x ∈ b.source) :
    ∃ v : ℝ, HasDerivAt (fun s => (b (γ s)).1.1) v x ∧
      HasDerivAt (fun s => (b (γ s)).1.2) 0 x ∧
      HasDerivAt (fun s => (b (γ s)).2)
        (-((A.coefficients b).P (b (γ x)).1.1 (b (γ x)).1.2) * v) x := by
  have hg := (h.smooth x hx).mdifferentiableAt one_ne_zero
  have hd := mdifferentiableAt_iff_differentiableAt.mp ((hb.forward hp).comp x hg)
  have he := mfderiv_comp_apply x (hb.forward hp) hg 1
  rw [mfderiv_eq_fderiv] at he
  let V := chartVector b (γ x) (mfderiv I₁ I₃ γ x 1)
  change fderiv ℝ (b ∘ γ) x 1 = V at he
  have hh := hd.hasFDerivAt.hasDerivAt
  rw [he] at hh
  obtain ⟨he',h₂⟩ := (hb.unstable hp).mp (h.tangent x hx)
  rw [hb.coordinates hp] at he'
  change (A.coefficients b).P (b (γ x)).1.1 (b (γ x)).1.2 * V.1.1 +
    (A.coefficients b).Q (b (γ x)).1.1 (b (γ x)).1.2 * V.1.2 + V.2 = 0 at he'
  change V.1.2 = 0 at h₂
  rw [h₂,mul_zero,add_zero] at he'
  refine ⟨V.1.1,hh.fst.fst,?_,?_⟩
  · exact h₂ ▸ hh.fst.snd
  rw [neg_mul,show -((A.coefficients b).P (b (γ x)).1.1 (b (γ x)).1.2 * V.1.1) =
    V.2 by linarith only [he']]
  exact hh.snd

/-- A continuously differentiable extension of the unstable origin on one plaque.
Clipping the coordinate extends the coefficient before integration. -/
theorem plaque_origin (hy : y ∈ labels U) :
    ∃ f : ℝ → ℝ, ∀ x ∈ labels U, (outer_origin U).u x y = f x ∧
      HasDerivAt f (-((A.coefficients U.b).P x y)) x := by
  let R := outer_origin U
  let d := 2*U.r
  let q := fun x : ℝ => max (-d) (min d x)
  have hd : 0 ≤ d := mul_nonneg two_pos.le U.pos.le
  have hq (x : ℝ) : q x ∈ labels U := by
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact ⟨le_max_left _ _,max_le (by change -d ≤ d; linarith) (min_le_left _ _)⟩
  let g := fun x => (A.coefficients U.b).P (q x) y
  have hg : Continuous g := by
    have hc := U.adapted.continuous_coefficients (labels_target U)
    exact hc.first.comp_continuous (f := fun u => (q u,y)) (by unfold q; fun_prop)
      (fun x => ⟨hq x,hy⟩)
  have he (x) (hx : x ∈ labels U) : g x = (A.coefficients U.b).P x y := by
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hx
    change -d ≤ x ∧ x ≤ d at hx
    simp only [g,q,min_eq_right hx.2,max_eq_right hx.1]
  refine ⟨fun x => R.u R.a y - ∫ u in R.a..x, g u,?_⟩
  intro x hx
  constructor
  · have hr : R.u x y - R.u R.a y = -(∫ u in R.a..x, (A.coefficients U.b).P u y) :=
      R.regular.unstable R.ha R.ha hx hy
    have hi : (∫ u in R.a..x, g u) = ∫ u in R.a..x, (A.coefficients U.b).P u y :=
      intervalIntegral.integral_congr fun u hu => he u (R.first.uIcc_subset R.ha hx hu)
    change R.u x y = R.u R.a y - ∫ u in R.a..x, g u
    rw [hi]
    linarith only [hr]
  rw [← he x hx]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable R.a x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_sub _

end

section
open Set Real Metric
open Flows.Anosov.Flow Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a c : ℝ} {U : Passage.Box A}

/-- A constant coordinate on a segment. -/
theorem constant_on_segment {f : ℝ → ℝ} (h : ∀ x ∈ Icc a c, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a c, f x = f a :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => (h x (Ico_subset_Icc_self hx)).hasDerivWithinAt

/-- The stable label and the strong unstable height are constant. -/
theorem arc_fixed (h : A.UnstableSegment γ a c) (hs : MapsTo γ (Icc a c) U.outerBox) :
    ∀ x ∈ Icc a c, (U.b (γ x)).1.2 = (U.b (γ a)).1.2 ∧
      (outer_origin U).unstableHeight (γ x) = (outer_origin U).unstableHeight (γ a) := by
  let y := (U.b (γ a)).1.2
  have ha := left_mem_Icc.mpr h.lt.le
  have hp (x) (hx : x ∈ Icc a c) := outer_labels U (hs hx).2
  have hd (x) (hx : x ∈ Icc a c) := arc_derivatives h U.adapted hx (hs hx).1
  have hy : ∀ x ∈ Icc a c, (U.b (γ x)).1.2 = y := by
    apply constant_on_segment (f := fun x => (U.b (γ x)).1.2)
    intro x hx
    exact (hd x hx).choose_spec.2.1
  obtain ⟨f,hf⟩ := plaque_origin (hp a ha).2
  have ht : ∀ x ∈ Icc a c, (U.b (γ x)).2 - f (U.b (γ x)).1.1 =
      (U.b (γ a)).2 - f (U.b (γ a)).1.1 := by
    apply constant_on_segment (f := fun x => (U.b (γ x)).2 - f (U.b (γ x)).1.1)
    intro x hx
    obtain ⟨v,hv,_,hw⟩ := hd x hx
    rw [hy x hx] at hw
    have hj := hw.sub ((hf _ (hp x hx).1).2.comp x hv)
    simpa only [y,sub_self,Function.comp_def] using! hj
  intro x hx
  refine ⟨hy x hx,?_⟩
  unfold Heights.unstableHeight
  rw [hy x hx,(hf _ (hp x hx).1).1,(hf _ (hp a ha).1).1]
  exact ht x hx

end

section
open Set Real Metric
open Flows.Anosov.Flow Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {W : Set M} {l C : ℝ} {U : Passage.Box A}

/-- Any point of the segment supplies the same two plaque coordinates. -/
theorem segment_fixed (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) :
    ∀ p ∈ W, ∀ q ∈ W, (U.b p).1.2 = (U.b q).1.2 ∧
      (outer_origin U).unstableHeight p = (outer_origin U).unstableHeight q := by
  obtain ⟨γ,a,b,h,rfl,_⟩ := h
  have hh := arc_fixed (U := U) h (mapsTo_iff_image_subset.mpr hs)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
  exact ⟨(hh x hx).1.trans (hh z hz).1.symm,(hh x hx).2.trans (hh z hz).2.symm⟩

/-- Label width from geometric length, in either orientation. -/
theorem segment_width (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hC : 0 < C)
    (hc : ∀ p ∈ U.outerBox, Compares A U.b C p) :
    ∃ a b, Ioo a b ⊆ (fun p => (U.b p).1.1) '' W ∧ l/C ≤ b-a := by
  obtain ⟨γ,a,b,h,rfl,rfl⟩ := h
  have hg : MapsTo γ (Icc a b) U.outerBox := mapsTo_iff_image_subset.mpr hs
  have hw := h.horizontal_bound U.adapted (fun _ hz => (hg hz).1)
    (fun _ hz => hc _ (hg hz)) (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt
  rw [show A.arcCoord γ a a=0 by simp [arcCoord],sub_zero,mul_comm] at hw
  let g := fun x => (U.b (γ x)).1.1
  have hd : ContinuousOn g (Icc a b) := U.b.continuousOn.fst.fst.comp
    (fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt) (fun _ hz => (hg hz).1)
  have hi : uIcc (g a) (g b) ⊆ g '' Icc a b := by
    rw [← uIcc_of_le h.lt.le] at hd ⊢
    exact intermediate_value_uIcc hd
  rw [image_image]
  refine ⟨min (g a) (g b),max (g a) (g b),Ioo_subset_Icc_self.trans hi,?_⟩
  have hm : |g b - g a| = max (g a) (g b) - min (g a) (g b) := by
    rcases le_total (g a) (g b) with hk | hk
    · rw [abs_of_nonneg (sub_nonneg.mpr hk),max_eq_right hk,min_eq_left hk]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hk),max_eq_left hk,min_eq_right hk]
  rw [← hm]
  exact (div_le_iff₀ hC).mpr hw

end

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {U : Passage.Box A}
    {W : Set M}

/-- First marginal on an unstable segment.
Use any point of the segment to fix the stable label and strong height. -/
def segmentMeasure (U : Passage.Box A) (ν : Measure ℝ) (W : Set M) (p : M) :=
  arcMeasure ν ((fun z => (U.b z).1.1) '' W)
    (fun u => strong (outer_origin U) ((u,(U.b p).1.2),(outer_origin U).unstableHeight p))

end

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {W : Set M} {U : Passage.Box A} {l : ℝ} {p q : M}

def projection (U : Passage.Box A) (p : M) := (U.b p).1.1
/-- Parametrization at fixed stable label and unstable height. -/
def segmentMap (U : Passage.Box A) (p : M) (x : ℝ) :=
  strong (outer_origin U) ((x,(U.b p).1.2),(outer_origin U).unstableHeight p)

/-- Recovering a point from its own label. -/
theorem segment_left (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hp : p ∈ W)
    (hq : q ∈ W) : segmentMap U p (projection U q) = q := by
  obtain ⟨hy,ht⟩ := segment_fixed h hs p hp q hq
  unfold segmentMap projection
  rw [hy,ht]
  exact ((outer_origin U).recover q (hs hq).1).1

/-- Labels on a compact interval and continuous parametrization. -/
theorem segment_labels (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hp : p ∈ W) :
    let I := projection U '' W
    IsCompact I ∧ IsPreconnected I ∧ I ⊆ labels U ∧ ContinuousOn (segmentMap U p) I ∧
    ∀ x ∈ I, segmentMap U p x ∈ W ∧ projection U (segmentMap U p x) = x ∧
      (U.b (segmentMap U p x)).1.2 = (U.b p).1.2 := by
  intro I
  have hc : ContinuousOn (projection U) W :=
    U.b.continuousOn.fst.fst.mono fun _ hz => (hs hz).1
  have hi : IsCompact I := h.compact.1.image_of_continuousOn hc
  have ho : IsPreconnected W := by
    obtain ⟨γ,a,b,hg,rfl,_⟩ := h
    exact isPreconnected_Icc.image γ (fun z hz => (hg.smooth z hz).continuousAt.continuousWithinAt)
  have hd : I ⊆ labels U := image_subset_iff.mpr fun _ hz => (outer_labels U (hs hz).2).1
  refine ⟨hi,ho.image _ hc,hd,continuous_strong (outer_origin U) hi hd
    (outer_labels U (hs hp).2).2 _,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  rw [segment_left h hs hp hq]
  exact ⟨hq,rfl,(segment_fixed h hs q hq p hp).1⟩

/-- Positive mass of the projected labels. -/
theorem projection_positive [MeasurableSpace M] {μ : Measure M} (B : MeasuredBox μ U)
    (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hl : 0 < l) :
    0 < B.ν.real (projection U '' W) := by
  obtain ⟨p,hp⟩ := h.compact.2
  obtain ⟨_,ho,hd,_,_⟩ := segment_labels h hs hp
  obtain ⟨C,hC,hc⟩ := compact_scale U.adapted U.compact_outer (fun _ hz => hz.1)
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨a,b,hab,hw⟩ := segment_width h hs hC' hc
  have ha := sub_pos.mp ((div_pos hl hC').trans_le hw)
  have hn : (interior (projection U '' W)).Nonempty :=
    (nonempty_Ioo.mpr ha).mono (interior_maximal hab isOpen_Ioo)
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := B.horizontal
  have hOrd := isPreconnected_iff_ordConnected.mp ho
  exact (k _ _ hOrd hOrd Subset.rfl hd hn).1

end

end Flows.Anosov.Visits
