module

public import Flows.Anosov.Records.RecordsTerminalBounds
public import Flows.Anosov.Visits.VisitsAtlasPowers

/-! # Terminal estimates on translated arcs -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {α : ℝ}
    {P : Parameters A} {U : Passage.Box A} {G : Measure M → Prop}

/-- Translated measures.
Allow a uniformly bounded time shift. -/
def Moved (A : Flow M) (G : Measure M → Prop) (T : ℝ) (ζ : Measure M) :=
  ∃ ξ s, G ξ ∧ |s| ≤ T ∧ ζ = ξ.map (A.act s)

/-- Bounded translations.
Control the change in the time integral. -/
theorem shifted_decay (ha : 0 < α) (h : ChartDecay A μ α G) (T : ℝ) :
    ChartDecay A μ α (Moved A G T) := by
  intro F B hF hn
  obtain ⟨ε,hε,h'⟩ := h _ _ hF hn
  refine ⟨ε,hε,?_⟩
  intro ρ hr
  obtain ⟨D,d,hD,hd,hg⟩ := h' ρ hr
  let K := exp (ρ*(2*B*T))
  have hK : 0 < K := exp_pos _
  refine ⟨K*D,d,mul_pos hK hD,hd,?_⟩
  rintro _ ⟨ξ,s,hξ,hs,rfl⟩ t ht
  have hc := hF.continuous ha
  have hf : Continuous (future A F ρ t) :=
    (continuous_const.mul (total_continuous A hc t)).rexp
  rw [lintegral_map hf.measurable.ennreal_ofReal (A.spatial s).continuous.measurable,
    mul_assoc,ENNReal.ofReal_mul hK.le]
  refine le_trans ?_ (mul_le_mul_right (hg ξ hξ t ht) _)
  rw [← lintegral_const_mul _ hf.measurable.ennreal_ofReal]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul hK.le]
  apply ENNReal.ofReal_le_ofReal
  unfold K future
  rw [← exp_add,exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_of_abs_le (shift_bound A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) s t x),mul_le_mul_of_nonneg_left hs hF.nonneg]) hr.1.le

variable [IsFiniteMeasure μ]

/-- One measured box.
Use the transverse measure of a measured box. -/
theorem box_decay (B : MeasuredBox μ U) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (ha : 0 < α) :
    ∃ δ > 0, ∀ l > 0, ChartDecay A μ α (TerminalFamily (outer_origin U) B.ν
      (closedBall (0:Coordinates) (2*U.r)) δ l) := by
  let := B.finite
  let := B.first
  let := B.second
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hn : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  let R := outer_origin U
  obtain ⟨s,δ,hδ,h⟩ := terminal_families R μ hi hi hn hn B.horizontal B.vertical
    B.density.lower (isCompact_closedBall _ _) U.outer (outer_labels U)
  refine ⟨δ,hδ,?_⟩
  intro l hl F H hF hneg
  obtain ⟨L,hL,h'⟩ := h l hl
  obtain ⟨ε,hε,hg⟩ := finite_decay
    (P := fun p : Patch R => Visits.Family μ R p.N B.ν B.σ B.c (L p)) s F
    (fun p _ => chart_decay hp he hμ hw R B.inside B.density p.N (hL p) ha F H hF hneg)
  refine ⟨ε,hε,?_⟩
  intro ρ hr
  obtain ⟨D,d,hD,hd,hξ⟩ := hg ρ hr
  exact ⟨D,d,hD,hd,fun ξ hξ' => hξ ξ (h' ξ hξ')⟩

/-- Atlas estimates.
Choose a common width before fixing terminal lengths and time shifts. -/
theorem atlas_decay (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (ha : 0 < α) :
    ∃ δ > 0, ∀ l > 0, ∀ T : ℝ, ChartDecay A μ α (Moved A (AtlasFamily B δ l) T) := by
  classical
  choose d hd h using fun i : P.s =>
    box_decay (B i.val i.property) hp he hμ (covered_product B) ha
  obtain ⟨U,hU⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d
    ⟨⟨U,hU⟩,Finset.mem_univ _⟩
  refine ⟨d i,hd i,?_⟩
  intro l hl T
  apply shifted_decay ha _ T
  intro F H hF hneg
  let G (j : P.s) := TerminalFamily (outer_origin j.val) (B j.val j.property).ν
    (closedBall (0:Coordinates) (2*j.val.r)) (d j) l
  obtain ⟨ε,hε,g⟩ := finite_decay (P := G) Finset.univ F
    (fun j _ => h j l hl F H hF hneg)
  refine ⟨ε,hε,?_⟩
  intro ρ hr
  obtain ⟨D,c,hD,hc,g'⟩ := g ρ hr
  refine ⟨D,c,hD,hc,?_⟩
  rintro ξ ⟨W,hW,z,hz,Q,hq,hm,hs,hw,hξ⟩
  exact g' ξ ⟨⟨W,hW⟩,Finset.mem_univ _,z,hz,Q,hq,hm,
    hs.trans (ball_subset_ball (hi ⟨W,hW⟩ (Finset.mem_univ _))),hw,hξ⟩

end Flows.Anosov.Records
