module

public import Flows.Anosov.Visits.VisitsMeasuredBox

/-! # Fractional integral estimates on terminal boxes -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] {μ : Measure M}

/-- Family over the atlas.
Allow the terminal box to vary in the finite atlas. -/
def AtlasFamily (B : ∀ U ∈ P.s, MeasuredBox μ U) (δ l : ℝ) (ξ : Measure M) :=
  ∃ U, ∃ hU : U ∈ P.s, TerminalFamily (outer_origin U) (B U hU).ν
    (closedBall (0:Coordinates) (2*U.r)) δ l ξ

/-- Common comparison factor.
Take uniform bounds on the ratios of the density constants. -/
theorem atlas_ratio (B : ∀ U ∈ P.s, MeasuredBox μ U) :
    ∃ k > 0, ∀ U, ∀ hU : U ∈ P.s, ∀ W, ∀ hW : W ∈ P.s,
      k ≤ ((B W hW).c/(B W hW).C)*((B U hU).c/(B U hU).C) := by
  classical
  let f (i : P.s) := (B i.val i.property).c/(B i.val i.property).C
  have hf (i : P.s) : 0 < f i :=
    div_pos (B i.val i.property).density.lower (B i.val i.property).density.upper
  obtain ⟨U,hU⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f
    ⟨⟨U,hU⟩,Finset.mem_univ _⟩
  exact ⟨_,mul_pos (hf i) (hf i),fun V hV W hW =>
    mul_le_mul (hi ⟨W,hW⟩ (Finset.mem_univ _)) (hi ⟨V,hV⟩ (Finset.mem_univ _))
      (hf i).le (hf ⟨W,hW⟩).le⟩

variable [BorelSpace M] [IsFiniteMeasure μ] {F : M → ℝ} {η H : ℝ}

/-- Powers on one outer box.
Choose a uniform terminal radius by compactness. -/
theorem box_powers (B : MeasuredBox μ U) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0) :
    ∃ δ > 0, ∀ l > 0, PowerBound A F (TerminalFamily (outer_origin U) B.ν
      (closedBall (0:Coordinates) (2*U.r)) δ l) := by
  let := B.finite
  let := B.first
  let := B.second
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hn' : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  exact terminal_powers (outer_origin U) hi hi hn' hn' B.horizontal B.vertical
    (isCompact_closedBall _ _) U.outer (outer_labels U) hp he hμ hw B.inside B.density hη hF hn

/-- Powers over the atlas.
Choose the lower width after the common upper radius. -/
theorem atlas_powers (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0) :
    ∃ δ > 0, ∀ l > 0, PowerBound A F (AtlasFamily B δ l) := by
  classical
  choose d hd h using fun i : P.s =>
    box_powers (B i.val i.property) hp he hμ (covered_product B) hη hF hn
  obtain ⟨U,hU⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d
    ⟨⟨U,hU⟩,Finset.mem_univ _⟩
  refine ⟨d i,hd i,?_⟩
  intro l hl
  let G (j : P.s) := TerminalFamily (outer_origin j.val) (B j.val j.property).ν
    (closedBall (0:Coordinates) (2*j.val.r)) (d j) l
  obtain ⟨ε,hε,g⟩ := finite_families (P := G) Finset.univ
    (fun τ p => (improper A F p)^τ) (fun j _ => h j l hl)
  refine ⟨ε,hε,?_⟩
  intro τ hτ
  obtain ⟨D,hD,g'⟩ := g τ hτ
  refine ⟨D,hD,?_⟩
  rintro ξ ⟨W,hW,z,hz,Q,hq,hm,hs,hw,hξ⟩
  exact g' ξ ⟨⟨W,hW⟩,Finset.mem_univ _,z,hz,Q,hq,hm,
    hs.trans (ball_subset_ball (hi ⟨W,hW⟩ (Finset.mem_univ _))),hw,hξ⟩

end Flows.Anosov.Visits
