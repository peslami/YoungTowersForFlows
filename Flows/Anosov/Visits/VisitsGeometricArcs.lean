module

public import Flows.Anosov.Visits.VisitsArcRange
public import Flows.Anosov.Passages.AnosovResidualTransfer
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # Jacobian bounds for a finite atlas of unstable arcs -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Transverse Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A}

/-- A uniform bound for the unstable origin height. -/
theorem atlas_height (P : Parameters A) :
    ∃ L > 0, ∀ U ∈ P.s, ∀ x ∈ labels U, ∀ y ∈ labels U,
      |(outer_origin U).u x y| ≤ L := by
  classical
  choose K hK h using fun i : P.s => disk_bound i.val 0
  obtain ⟨U,hU⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ K
    ⟨⟨U,hU⟩,Finset.mem_univ _⟩
  refine ⟨K i,hK i,?_⟩
  intro V hV x hx y hy
  exact (by simpa only [zero_add] using h ⟨V,hV⟩ x hx y hy :
    |(outer_origin V).u x y| ≤ K ⟨V,hV⟩).trans (hi ⟨V,hV⟩ (Finset.mem_univ _))

end

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U : Passage.Box A}
    {W : Set M} {p q : M} {l : ℝ}

omit [BorelSpace M] in
/-- Independence of the point used to specify the plaque. -/
theorem segment_equal (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox)
    (hp : p ∈ W) (hq : q ∈ W) (ν : Measure ℝ) :
    segmentMeasure U ν W p = segmentMeasure U ν W q := by
  obtain ⟨hy,ht⟩ := segment_fixed h hs p hp q hq
  unfold segmentMeasure
  rw [hy,ht]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Recovering the physical segment from its labels. -/
theorem segment_image (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox) (hp : p ∈ W) :
    let R := outer_origin U
    let γ := fun u => strong R ((u,(U.b p).1.2),R.unstableHeight p)
    γ '' ((fun z => (U.b z).1.1) '' W) = W := by
  intro R γ
  rw [image_image]
  have hh (q : M) (hq : q ∈ W) : γ (U.b q).1.1 = q := by
    obtain ⟨hy,ht⟩ := segment_fixed h hs p hp q hq
    unfold γ R
    rw [hy,ht]
    exact ((outer_origin U).recover q (hs hq).1).1
  exact EqOn.image_eq_self (fun z hz => hh z hz)

/-- The normalized measure has full mass on the segment. -/
theorem segment_mass (B : MeasuredBox μ U) (h : A.hasArcLength l W) (hs : W ⊆ U.outerBox)
    (hp : p ∈ W) (hl : 0 < l) :
    segmentMeasure U B.ν W p univ = 1 ∧ segmentMeasure U B.ν W p W = 1 := by
  let D := (fun z => (U.b z).1.1) '' W
  let R := outer_origin U
  let γ := fun u => strong R ((u,(U.b p).1.2),R.unstableHeight p)
  have : IsFiniteMeasure B.ν := B.first
  have hD : IsCompact D := h.compact.1.image_of_continuousOn
    (U.b.continuousOn.fst.fst.mono (fun _ hz => (hs hz).1))
  have hD' : D ⊆ labels U := image_subset_iff.mpr fun _ hz => (outer_labels U (hs hz).2).1
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hn : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨C,hC,hc⟩ := compact_scale U.adapted U.compact_outer (fun _ hz => hz.1)
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨a,b,hab,hw⟩ := segment_width h hs hC' hc
  obtain ⟨k,hk,hk'⟩ := terminal_mass B.horizontal hi R.first hn (div_pos hl hC')
  have hm : B.ν D ≠ 0 := by
    have hj := hk.trans_le (hk' D hD' a b hab hw)
    exact fun he => hj.ne' (by simp only [Measure.real,he,ENNReal.toReal_zero])
  have hg : AEMeasurable γ (B.ν.restrict D) :=
    ((continuous_strong R hi Subset.rfl (outer_labels U (hs hp).2).2 _).mono hD').aemeasurable
      hD.measurableSet
  have he : γ ⁻¹' W ∩ D = D := inter_eq_self_of_subset_right
    (image_subset_iff.mp (segment_image h hs hp).subset)
  refine ⟨normalized_mass hm hg,?_⟩
  change arcMeasure B.ν D γ W = _
  rw [arcMeasure,smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable hg
    h.compact.1.measurableSet,Measure.restrict_apply' hD.measurableSet,he,
    ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]

end

section
open Set Real Metric MeasureTheory
open Flows.Anosov.Flow Relative Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : Parameters A}
    {l : ℝ} {ξ : Measure M}

/-- The geometric arcs in the atlas.
Include the invariant measure and every strong unstable segment
contained in any one of the closed outer boxes. -/
def GeometricArcs (B : ∀ U ∈ P.s, MeasuredBox μ U) (l : ℝ) (ξ : Measure M) :=
  ξ = μ ∨ ∃ U, ∃ hU : U ∈ P.s, ∃ W ⊆ U.outerBox, ∃ r ≥ l, A.hasArcLength r W ∧
    ∃ p ∈ W, ξ = segmentMeasure U (B U hU).ν W p

omit [BorelSpace M] in
/-- Uniform bounds for the label width and the phase. -/
theorem geometric_arcs (B : ∀ U ∈ P.s, MeasuredBox μ U) (hl : 0 < l) (T : ℝ) :
    ∃ d ∈ Ioc 0 l, ∃ H ≥ T, ∀ ξ, GeometricArcs B l ξ → AtlasArcs B d H ξ := by
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  obtain ⟨L,_,hL⟩ := atlas_height P
  have hC' := zero_lt_one.trans_le hC
  refine ⟨min l (l/C),⟨lt_min hl (div_pos hl hC'),min_le_left _ _⟩,max T (2+L),
    le_max_left _ _,?_⟩
  rintro ξ (rfl | ⟨U,hU,W,hs,r,hr,h,p,hp,rfl⟩)
  · exact Or.inl rfl
  have hd := outer_labels U (hs hp).2
  have hD : IsCompact ((fun z => (U.b z).1.1) '' W) :=
    h.compact.1.image_of_continuousOn (U.b.continuousOn.fst.fst.mono fun _ hz => (hs hz).1)
  obtain ⟨a,b,hab,hw⟩ := segment_width h hs hC' (hc U hU)
  have ht : |(outer_origin U).unstableHeight p| ≤ 2+L :=
    (abs_sub _ _).trans (add_le_add (U.in_disk (hs hp)).2 (hL U hU _ hd.1 _ hd.2))
  refine Or.inr ⟨U,hU,_,hd.2,_,ht.trans (le_max_right _ _),_,?_,hD.measurableSet,
    ⟨a,b,hab,(min_le_right _ _).trans ((div_le_div_of_nonneg_right hr hC'.le).trans hw)⟩,rfl⟩
  exact image_subset_iff.mpr fun _ hz => (outer_labels U (hs hz).2).1

end

section
open Set MeasureTheory Real
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {P : Parameters A} {V : Volume M} {l δ : ℝ}

/-- One exponent for the invariant measure and all arcs.
Both signs use the same exponent, coefficient and rate. The upper
displacement limit is unnecessary once a positive lower width is fixed. -/
theorem atlas_jacobian (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hv : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ) (hl : 0 < l) (T : ℝ) :
    ∃ ρ D d E : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ 0 < E ∧
      ∀ ξ, AtlasArcs B l T ξ →
        (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
          (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
            ∂ξ) ≤ ENNReal.ofReal (D * exp (-d*t))) ∧
        (∫⁻ x, (improper A (signed (divergence v) δ true) x)^ρ ∂ξ) ≤ ENNReal.ofReal E ∧
        ∀ᵐ x ∂ξ, improper A (signed (divergence v) δ true) x < ∞ := by
  have : CompactSpace M := A.compact
  obtain ⟨hd,H,hF⟩ := divergence_holder v hv
  have hf := hF.continuous one_pos
  have hi : Integrable (divergence v) μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ρ,D,d,hr,hD,hd',hh⟩ := simultaneous (m := ∫ x, divergence v x ∂μ)
    (F := divergence v) (δ := δ) (A := A) (P := AtlasArcs B l T)
    (fun a h₀ => atlas_arcs_decay B hp he hμ one_pos hl T _ _ (signed_holder hF δ a)
      (signed_negative hμ hi hm a h₀))
  let E := exp (ρ*(H+|δ|)) * (∑' n : ℕ, D*exp (-d*n))
  refine ⟨ρ,D,d,max 1 E,hr,hD,hd',one_pos.trans_le (le_max_left _ _),?_⟩
  intro ξ hξ
  constructor
  · intro a h₀ t ht
    refine le_trans ?_ (hh a h₀ ξ hξ t ht)
    apply lintegral_mono
    intro x
    dsimp only
    rw [signed_identity A hf (jac_exponential v hd hf t x)]
  have hu := signed_holder hF δ true
  have hi' := improper_integral A (hu.continuous one_pos) hu.bound hu.nonneg
    ⟨hr.1,hr.2.le⟩ hd' hD.le (fun n => hh true (Or.inl rfl) ξ hξ n (Nat.cast_nonneg _))
  exact ⟨hi'.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    improper_finite A (hu.continuous one_pos) hr.1 hi'⟩

end

end Flows.Anosov.Visits
