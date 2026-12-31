module

public import Flows.Anosov.Visits.VisitsMeasuredVisits

/-! # Common estimates on terminal measures -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] {μ : Measure M}
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Subfamily bounds.
Retain the same constants when restricting a family of measures. -/
theorem restrict_bounds {S T : Measure M → Prop} (hs : ∀ ξ, S ξ → T ξ)
    (h : PowerBound A F T ∧ WeightBound A χ a T) :
    PowerBound A F S ∧ WeightBound A χ a S := by
  obtain ⟨⟨ε,hε,g⟩,⟨ρ,D,hρ,hD,h'⟩⟩ := h
  refine ⟨⟨ε,hε,?_⟩,ρ,D,hρ,hD,fun ξ hξ => h' ξ (hs ξ hξ)⟩
  intro τ hτ
  obtain ⟨C,hC,hg⟩ := g τ hτ
  exact ⟨C,hC,fun ξ hξ => hg ξ (hs ξ hξ)⟩

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- Both bounds on one box.
Use compactness to choose the terminal radius before the lower width. -/
theorem Cutoff.box_estimates (h : Cutoff K φ) (hχ : Visit χ)
    (B : MeasuredBox μ U) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3) :
    ∃ δ > 0, ∀ l > 0,
      let S := TerminalFamily (outer_origin U) B.ν (closedBall (0:Coordinates) (2*U.r)) δ l
      PowerBound A F S ∧ WeightBound A (visits A F χ φ) a S := by
  let := B.finite
  let := B.first
  let := B.second
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hn' : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨s,δ,hδ,g⟩ := terminal_families (outer_origin U) μ hi hi hn' hn' B.horizontal B.vertical
    B.density.lower (isCompact_closedBall _ _) U.outer (outer_labels U)
  refine ⟨δ,hδ,?_⟩
  intro l hl
  obtain ⟨L,hL,h'⟩ := g l hl
  exact restrict_bounds h' (common_bounds s (fun W _ =>
    h.terminal_bounds hχ hp he hμ hw (outer_origin U) B.inside B.density W.N (hL W)
      hη hh hF hn ha hm))

/-- Both bounds on the atlas.
Combine the uniform estimates over finitely many boxes. -/
theorem Cutoff.atlas_estimates (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3) :
    ∃ δ > 0, ∀ l > 0, PowerBound A F (AtlasFamily B δ l) ∧
      WeightBound A (visits A F χ φ) a (AtlasFamily B δ l) := by
  classical
  choose d hd h' using fun i : P.s =>
    h.box_estimates hχ (B i.val i.property) hp he hμ (covered_product B) hη hF hh hn ha hm
  obtain ⟨U,hU⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d
    ⟨⟨U,hU⟩,Finset.mem_univ _⟩
  refine ⟨d i,hd i,?_⟩
  intro l hl
  let S (j : P.s) := TerminalFamily (outer_origin j.val) (B j.val j.property).ν
    (closedBall (0:Coordinates) (2*j.val.r)) (d j) l
  refine restrict_bounds ?_ (common_bounds (P := S) Finset.univ (fun j _ => h' j l hl))
  rintro ξ ⟨W,hW,z,hz,Q,hq,hq',hs,hw,hξ⟩
  exact ⟨⟨W,hW⟩,Finset.mem_univ _,z,hz,Q,hq,hq',
    hs.trans (ball_subset_ball (hi ⟨W,hW⟩ (Finset.mem_univ _))),hw,hξ⟩

end Flows.Anosov.Visits
