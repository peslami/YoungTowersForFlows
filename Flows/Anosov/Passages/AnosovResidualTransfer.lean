module

public import Flows.Anosov.Passages.AnosovResidualGraph
public import Flows.Anosov.Passages.AnosovResidualSegments
public import Flows.Anosov.Sections.SectionArcRates
public import Flows.Anosov.RelativeMotion.RelativeStableIntegral
public import Flows.Anosov.Passages.TransverseAtoms

/-! # Uniform transport of short terminal arcs -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Transverse Relative
open Passage (domain flight)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U V : Passage.Box A} {T l l' : ℝ} {W : Set M} {p : M}

/-- The projected label after elapsed time. -/
def arrive (U V : Passage.Box A) (T : ℝ) (p : M) (x : ℝ) : ℝ :=
  projection V (A.act T (segmentMap U p x))

/-- The map between projected intervals.
Both inverses come from the geometric segments, independently
of the number of charts traversed in between. -/
theorem segment_arrival (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hp : p ∈ W)
    (h' : A.hasArcLength l' (A.act T '' W)) (hs' : A.act T '' W ⊆ V.outerBox) :
    let I := projection U '' W
    let I' := projection V '' (A.act T '' W)
    let X := arrive U V T p
    InjOn X I ∧ X '' I = I' ∧
      ∀ x ∈ I, A.act T (segmentMap U p x) = segmentMap V (A.act T p) (X x) := by
  intro I I' X
  have hg := (segment_labels h hs hp).2.2.2.2
  have ht : ∀ x ∈ I, A.act T (segmentMap U p x) = segmentMap V (A.act T p) (X x) :=
    fun x hx => (segment_left h' hs' (mem_image_of_mem _ hp)
      (mem_image_of_mem _ (hg x hx).1)).symm
  refine ⟨?_,?_,ht⟩
  · intro x hx z hz hxz
    have he := (ht x hx).trans ((congrArg (segmentMap V (A.act T p)) hxz).trans (ht z hz).symm)
    have he' := congrArg (A.act (-T)) he
    rw [A.add,A.add,neg_add_cancel,A.zero,A.zero] at he'
    exact (hg x hx).2.1.symm.trans ((congrArg (projection U) he').trans (hg z hz).2.1)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ (hg x hx).1)
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  refine ⟨projection U q,mem_image_of_mem _ hq,?_⟩
  unfold X arrive
  rw [segment_left h hs hp hq]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Two-sided comparison for the actual strong segments.
The terminal stable label is interior. A one-sided transverse
interval suffices at a boundary label of the initial box.
Only the two densities enter the constants. -/
theorem segment_comparison (B : MeasuredBox μ U) (B' : MeasuredBox μ V)
    (ht : MeasurePreserving (A.act T) μ μ)
    (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hl : 0 < l) (hp : p ∈ W)
    (h' : A.hasArcLength l' (A.act T '' W)) (hs' : A.act T '' W ⊆ V.outerBox)
    (hz : (V.b (A.act T p)).1.2 ∈ interior (labels V)) :
    let ξ := segmentMeasure U B.ν W p
    let ξ' := segmentMeasure V B'.ν (A.act T '' W) (A.act T p)
    ∀ E, MeasurableSet E →
      (B.c/B.C)*(B'.c/B'.C)*ξ'.real E ≤ ξ.real (A.act T ⁻¹' E) ∧
      (B'.c/B'.C)*(B.c/B.C)*ξ.real (A.act T ⁻¹' E) ≤ ξ'.real E := by
  let I := projection U '' W
  let a := projection U p
  let y := (U.b p).1.2
  let γ := segmentMap U p
  let u := fun x => (U.b (γ x)).2
  have hy : y ∈ labels U := (outer_labels U (hs hp).2).2
  have ha : a ∈ I := mem_image_of_mem _ hp
  obtain ⟨hi,ho,hq,hg,hγ⟩ := segment_labels h hs hp
  obtain ⟨hi',_,hq',hg',_⟩ := segment_labels h' hs' (mem_image_of_mem _ hp)
  have hm : MapsTo γ I U.b.source := fun x hx => (hs (hγ x hx).1).1
  have hu : ContinuousOn u I := (U.b.continuousOn.comp hg hm).snd
  have he (x) (hx : x ∈ I) : U.b (γ x) = ((x,y),u x) :=
    Prod.ext (Prod.ext (hγ x hx).2.1 (hγ x hx).2.2) rfl
  have hd (x) (hx : x ∈ I) : ((x,y),u x) ∈ domain A U.b V.b T := by
    rw [← he x hx]
    refine ⟨U.b.map_source (hm hx),?_⟩
    change A.act T (U.b.symm (U.b (γ x))) ∈ V.b.source
    rw [U.b.left_inv (hm hx)]
    exact (hs' (mem_image_of_mem _ (hγ x hx).1)).1
  have hf (x) (hx : x ∈ I) :
      flight A U.b V.b T ((x,y),u x) = V.b (A.act T (γ x)) := by
    rw [← he x hx]
    exact congrArg (fun z => V.b (A.act T z)) (U.b.left_inv (hm hx))
  have hz' : (flight A U.b V.b T ((a,y),u a)).1.2 ∈ interior (labels V) := by
    rw [hf a ha,show γ a = p from segment_left h hs hp hp]
    exact hz
  obtain ⟨hin,hx,hk⟩ := segment_arrival h hs hp h' hs'
  have heq : EqOn (fun x => (flight A U.b V.b T ((x,y),u x)).1.1) (arrive U V T p) I :=
    fun x hx => congrArg (fun z : Coordinates => z.1.1) (hf x hx)
  exact graph_comparison B B' ht hi ho ha hu hd hy hz' hq hq' hi'.measurableSet
    (projection_positive B h hs hl) hg hg' (hin.congr heq.symm)
    ((image_congr heq).trans hx) (fun x hx => (hk x hx).trans
      (congrArg (segmentMap V (A.act T p)) (heq hx).symm))

end

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {W : Set M} {p : M} {l : ℝ}

/-- Every unstable segment has positive length. -/
theorem segment_pos (h : A.hasArcLength l W) : 0 < l := by
  obtain ⟨γ,a,b,h,rfl,rfl⟩ := h
  have he := h.coord_strict (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt
  rwa [show A.arcCoord γ a a = 0 by simp [arcCoord]] at he

/-- Stable labels in the core. -/
theorem core_label (hp : p ∈ U.core) : (U.b p).1.2 ∈ interior (labels U) := by
  have hh : U.b p ∈ ball (0:Coordinates) U.r := hp.2
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hh
  exact interior_maximal (inner_labels U) isOpen_ball hh.1.2

/-- Uniform size for any finite cover by open cores. -/
theorem cover_core {s : Finset (Passage.Box A)}
    (hc : ∀ p, ∃ U ∈ s, p ∈ U.core) :
    ∃ δ > 0, ∀ S r, A.hasArcLength r S → r ≤ δ → ∃ V ∈ s, S ⊆ V.core := by
  let := A.compact
  have hc : (univ : Set M) ⊆ ⋃ V : s, V.val.core := by
    intro x _
    obtain ⟨V,hV,hx⟩ := hc x
    exact mem_iUnion.mpr ⟨⟨V,hV⟩,hx⟩
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun V : s => V.val.toWindow.open_core) hc
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro S r ⟨γ,a,b,h,rfl,rfl⟩ hr
  obtain ⟨V,hV⟩ := hl _ (mem_univ (γ a))
  refine ⟨V.val,V.property,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hV ((h.diameter_le hx (left_mem_Icc.mpr h.lt.le)).trans_lt
    (hr.trans_lt (half_lt_self hδ)))

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Transport for an arbitrary finite cover. -/
theorem cover_comparison {s : Finset (Passage.Box A)}
    (hc : ∀ p, ∃ U ∈ s, p ∈ U.core) (B : ∀ U ∈ s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧
      ∀ U (hU : U ∈ s) V (hV : V ∈ s) T S r r' p,
        A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
        A.hasArcLength r' (A.act T '' S) → A.act T '' S ⊆ V.outerBox → r' ≤ δ →
        let ξ := segmentMeasure U (B U hU).ν S p
        let ξ' := segmentMeasure V (B V hV).ν (A.act T '' S) (A.act T p)
        ∀ E, MeasurableSet E → k * ξ'.real E ≤ ξ.real (A.act T ⁻¹' E) ∧
          k * ξ.real (A.act T ⁻¹' E) ≤ ξ'.real E := by
  obtain ⟨δ,hδ,hs⟩ := cover_core hc
  classical
  obtain ⟨x⟩ := A.connected.toNonempty
  obtain ⟨V,hV,_⟩ := hc x
  let f (i : s) := (B i.val i.property).c/(B i.val i.property).C
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i : (↥s × ↥s) => f i.2 * f i.1)
    ⟨(⟨V,hV⟩,⟨V,hV⟩),Finset.mem_univ _⟩
  have hf (j : s) : 0 < f j :=
    div_pos (B j.val j.property).density.lower (B j.val j.property).density.upper
  let k := f i.2 * f i.1
  have hk : 0 < k := mul_pos (hf _) (hf _)
  have hk' (U) (hU : U ∈ s) (W) (hW : W ∈ s) :
      k ≤ ((B W hW).c/(B W hW).C)*((B U hU).c/(B U hU).C) :=
    hi (⟨U,hU⟩,⟨W,hW⟩) (Finset.mem_univ _)
  refine ⟨δ,k*k,hδ,mul_pos hk hk,?_⟩
  intro U hU V hV T S r r' p h₁ h₂ h₃ h₄ h₅ h₆ ξ ξ' E hE
  obtain ⟨W,hW,hw⟩ := hs _ _ h₄ h₆
  let Z := A.act T '' S
  let q := A.act T p
  have hq : q ∈ Z := mem_image_of_mem _ h₃
  have hw' := hw.trans (W.core_inner.trans W.inner_outer)
  have hz := core_label (hw hq)
  have h := segment_comparison (B U hU) (B W hW) (hp T) h₁ h₂ (segment_pos h₁) h₃ h₄ hw' hz E hE
  change A.hasArcLength r' Z at h₄
  change Z ⊆ V.outerBox at h₅
  have he : A.act 0 '' Z = Z := EqOn.image_eq_self (fun z _ => A.zero z)
  have h' := segment_comparison (B V hV) (B W hW) (hp 0) h₄ h₅ (segment_pos h₄) hq
    (show A.hasArcLength r' (A.act 0 '' Z) by rwa [he]) (he.subset.trans hw')
    (by rw [A.zero]; exact hz) E hE
  have ht : A.act 0 ⁻¹' E = E := by ext z; rw [mem_preimage,A.zero]
  rw [he,A.zero,ht] at h'
  constructor
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hk' V hV W hW) measureReal_nonneg).trans h'.2) hk.le).trans ?_
    exact (mul_le_mul_of_nonneg_right (hk' W hW U hU) measureReal_nonneg).trans h.1
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hk' U hU W hW) measureReal_nonneg).trans h.2) hk.le).trans ?_
  exact (mul_le_mul_of_nonneg_right (hk' W hW V hV) measureReal_nonneg).trans h'.1

end

section
open Set Metric MeasureTheory
open Relative Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {U : Passage.Box A} {μ : Measure M} {I D : Set ℝ}

/-- Omitting either endpoint preserves the normalized marginal. -/
theorem assigned_interval (B : MeasuredBox μ U)
    (hi : IsCompact I) (ho : IsPreconnected I) (hn : I.Nonempty)
    (hs : I ⊆ labels U) (h₁ : interior I ⊆ D) (h₂ : D ⊆ I) :
    B.ν D = B.ν I ∧ B.ν.restrict D = B.ν.restrict I := by
  have : IsFiniteMeasure B.ν := B.first
  have hna : NoAtoms (B.ν.restrict (labels U)) :=
    no_atoms B.horizontal (isCompact_closedBall _ _) (outer_origin U).first
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  have hz (x : ℝ) : B.ν.restrict (labels U) {x} = 0 :=
    not_ne_iff.mp fun hx => hna.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr
      (pos_iff_ne_zero.mpr hx))
  have h₀ : Ioo (sInf I) (sSup I) ⊆ D :=
    (interior_maximal (inside (isPreconnected_iff_ordConnected.mp ho) hn) isOpen_Ioo).trans h₁
  have he : D =ᵐ[B.ν.restrict (labels U)] I := by
    have he' : Ioo (sInf I) (sSup I) =ᵐ[B.ν.restrict (labels U)] Icc (sInf I) (sSup I) :=
      Ioo_ae_eq_Icc' (hz _) (hz _)
    filter_upwards [he'] with x hx
    exact ⟨fun hx => h₂ hx,fun hw =>
      h₀ (hx.mpr (endpoints hi.bddBelow hi.bddAbove hw))⟩
  have hr := Measure.restrict_congr_set he
  rw [Measure.restrict_restrict_of_subset (h₂.trans hs),Measure.restrict_restrict_of_subset hs]
    at hr
  exact ⟨by simpa only [Measure.restrict_apply_univ] using
    congrArg (fun ν : Measure ℝ => ν univ) hr,hr⟩

end

section
open Set Metric MeasureTheory
open Flows.Anosov.Flow Relative Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {U : Passage.Box A}
    {W : Set M} {l : ℝ} {p : M} {Q : Set ℝ}

/-- The assigned marginal gives the same arc measure. -/
theorem assigned_segment (B : MeasuredBox μ U) (h : A.hasArcLength l W)
    (hs : W ⊆ U.outerBox) (hp : p ∈ W)
    (h₁ : interior (projection U '' W) ⊆ Q) (h₂ : Q ⊆ projection U '' W) :
    arcMeasure B.ν Q (segmentMap U p) = segmentMeasure U B.ν W p := by
  obtain ⟨hi,ho,hd,_,_⟩ := segment_labels h hs hp
  obtain ⟨he,hr⟩ := assigned_interval B hi ho ⟨_,mem_image_of_mem _ hp⟩ hd h₁ h₂
  unfold arcMeasure
  rw [he,hr]
  rfl

variable [BorelSpace M]

/-- For Lemma 11.7. Assigned endpoints on any finite cover by cores. -/
theorem cover_assigned {s : Finset (Passage.Box A)}
    (hc : ∀ p, ∃ U ∈ s, p ∈ U.core) (B : ∀ U ∈ s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧
      ∀ U (hU : U ∈ s) V (hV : V ∈ s) T S r r' p,
        A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
        A.hasArcLength r' (A.act T '' S) → A.act T '' S ⊆ V.outerBox → r' ≤ δ →
        let I := projection U '' S
        let I' := projection V '' (A.act T '' S)
        ∀ Q Q' : Set ℝ, interior I ⊆ Q → Q ⊆ I → interior I' ⊆ Q' → Q' ⊆ I' →
        let ξ := arcMeasure (B U hU).ν Q (segmentMap U p)
        let ξ' := arcMeasure (B V hV).ν Q' (segmentMap V (A.act T p))
        ∀ E, MeasurableSet E → k * ξ'.real E ≤ ξ.real (A.act T ⁻¹' E) ∧
          k * ξ.real (A.act T ⁻¹' E) ≤ ξ'.real E := by
  obtain ⟨δ,k,hδ,hk,h⟩ := cover_comparison hc B hp
  refine ⟨δ,k,hδ,hk,?_⟩
  intro U hU V hV T S r r' p h₁ h₂ h₃ h₄ h₅ h₆ I I' Q Q' hu hv hu' hv'
  have he := assigned_segment (B U hU) h₁ h₂ h₃ hu hv
  have he' := assigned_segment (B V hV) h₄ h₅ (mem_image_of_mem _ h₃) hu' hv'
  dsimp only
  rw [he,he']
  exact h U hU V hV T S r r' p h₁ h₂ h₃ h₄ h₅ h₆

end

end Flows.Anosov.Visits
