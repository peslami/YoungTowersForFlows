module

public import Flows.Anosov.Visits.VisitsArcCover
public import Flows.Anosov.Records.RecordsCellTransport
public import Flows.Anosov.Records.RecordsAtlasDecay
public import Flows.Anosov.Visits.VisitsReferenceShift

/-! # A finite cover of each label interval by short terminal arcs -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Transverse Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {d x y t T : ℝ}

/-- Uniform width up to both endpoints. -/
theorem short_width (hd : 0 < d) (hx : x ∈ labels U) :
    ∃ a b, Ioo a b ⊆ labels U ∩ ball x d ∧ min d U.r ≤ b-a := by
  have hm := lt_min hd U.pos
  have h₁ := min_le_left d U.r
  have h₂ := min_le_right d U.r
  rw [Relative.labels,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hx
  rcases le_total 0 x with h|h
  · refine ⟨x-min d U.r,x,?_,by linarith⟩
    rintro u ⟨hu,hu'⟩
    rw [mem_inter_iff,Relative.labels,mem_closedBall,mem_ball,Real.dist_eq,Real.dist_eq,sub_zero,
      abs_le,abs_lt]
    constructor <;> constructor <;> linarith
  refine ⟨x,x+min d U.r,?_,by linarith⟩
  rintro u ⟨hu,hu'⟩
  rw [mem_inter_iff,Relative.labels,mem_closedBall,mem_ball,Real.dist_eq,Real.dist_eq,sub_zero,
    abs_le,abs_lt]
  constructor <;> constructor <;> linarith

/-- One finite cover for every stable label and phase. -/
theorem short_cover (U : Passage.Box A) (hd : 0 < d) :
    ∃ S : Finset (labels U), labels U ⊆ ⋃ i : S, (labels U ∩ ball (i.val:ℝ) d) := by
  have hk : IsCompact (labels U) := isCompact_closedBall _ _
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover (fun i : labels U => ball (i:ℝ) d)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hd⟩)
  refine ⟨S,?_⟩
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hS hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx,h⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : Parameters A}

/-- Uniform bounded translation of the short arcs.
Use zero disk height over each center, then move by the prescribed
phase plus the unstable origin height there. -/
theorem short_moved (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (hd : 0 < d) (T : ℝ) :
    ∃ K : ℝ, ∀ x ∈ labels U, ∀ y ∈ labels U, ∀ t : ℝ, |t| ≤ T →
      Moved A (AtlasFamily B d (min d U.r)) K
        (arcMeasure (B U hU).ν (labels U ∩ ball x d)
          (fun u => strong (outer_origin U) ((u,y),t))) := by
  obtain ⟨L,_,hL⟩ := disk_bound U 0
  refine ⟨T+L,?_⟩
  intro x hx y hy t ht
  let R := outer_origin U
  let D := labels U ∩ ball x d
  have hD : MeasurableSet D := measurableSet_closedBall.inter measurableSet_ball
  have hc := continuous_strong R (D := labels U) (isCompact_closedBall _ _) Subset.rfl hy
    (0-R.u x y)
  refine ⟨arcMeasure (B U hU).ν D (fun u => strong R ((u,y),0-R.u x y)),
    t+R.u x y,⟨U,hU,((x,y),0),?_,D,inter_subset_left,hD,inter_subset_right,
      short_width hd hx,rfl⟩,?_,?_⟩
  · rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le (max_le hx hy) (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [U.pos])
  · exact (abs_add_le _ _).trans (add_le_add ht (by simpa [R] using hL x hx y hy))
  apply moved_arc hD (hc.mono inter_subset_left)
  intro u _
  unfold strong
  rw [A.add,show t + R.u x y + (0 - R.u x y) = t by ring]

end

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Passage Transverse Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : Parameters A}
    {U : Passage.Box A} {d l α : ℝ}

/-- Strong unstable arcs with prescribed lower width.
Keep the stable label and the strong height fixed. The assigned
unstable labels need only contain an open interval of that width. -/
def ArcRange (U : Passage.Box A) (ν : Measure ℝ) (l T : ℝ) (ξ : Measure M) :=
  ∃ y ∈ labels U, ∃ t : ℝ, |t| ≤ T ∧ ∃ D ⊆ labels U, MeasurableSet D ∧
    (∃ a b, Ioo a b ⊆ D ∧ l ≤ b-a) ∧
    ξ = arcMeasure ν D (fun u => strong (outer_origin U) ((u,y),t))

/-- Decay over normalized arcs of every larger width.
The finite cover and the time bound precede the potential and rate. -/
theorem box_cover_decay (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (hd : 0 < d) (ha : 0 < α)
    (h : ∀ l > 0, ∀ T : ℝ, ChartDecay A μ α (Moved A (AtlasFamily B d l) T))
    (hl : 0 < l) (T : ℝ) : ChartDecay A μ α (ArcRange U (B U hU).ν l T) := by
  let ν := (B U hU).ν
  have : IsFiniteMeasure ν := (B U hU).first
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hn : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  have hw {u : ℝ} (hu : 0 < u) :=
    terminal_mass (B U hU).horizontal hi (outer_origin U).first hn hu
  obtain ⟨k,hk,hk'⟩ := hw hl
  have h₀ := lt_min hd U.pos
  obtain ⟨j,hj,hj'⟩ := hw h₀
  obtain ⟨S,hS⟩ := short_cover U hd
  obtain ⟨K,hK⟩ := short_moved B hU hd T
  intro F H hF hneg
  obtain ⟨ε,hε,hg⟩ := h _ h₀ K F H hF hneg
  refine ⟨ε,hε,?_⟩
  intro ρ hρ
  obtain ⟨C,c,hC,hc,hb⟩ := hg ρ hρ
  refine ⟨k⁻¹ * (((Fintype.card S : ℝ) * ν.real univ + 1) * C),c,by positivity,hc,?_⟩
  rintro _ ⟨y,hy,t,ht,Q,hQ,hm,⟨a,b,hab,hl'⟩,rfl⟩ r hr
  have hf : Continuous (future A F ρ r) :=
    (continuous_const.mul (total_continuous A (hF.continuous ha) r)).rexp
  have hγ := continuous_strong (outer_origin U) (D := labels U) hi Subset.rfl hy t
  rw [mul_assoc k⁻¹,mul_assoc _ C]
  refine arc_cover_bound (hQ.trans hS) hk (hk' _ hQ a b hab hl')
    ((hγ.mono hQ).aemeasurable hm) hf.measurable.ennreal_ofReal ?_
    (fun i => hb _ (hK i.val i.val.property y hy t ht) r hr)
  intro i
  obtain ⟨a',b',hi',hl''⟩ := short_width hd i.val.property
  have hh := hj.trans_le (hj' _ inter_subset_left a' b' hi' hl'')
  exact ⟨fun heq => hh.ne' (by simp only [Measure.real,heq,ENNReal.toReal_zero]),
    (hγ.mono inter_subset_left).aemeasurable
      (measurableSet_closedBall.inter measurableSet_ball)⟩

end

section
open Set Real Metric MeasureTheory
open scoped ENNReal
open Flows.Anosov.Flow Relative Transverse Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : Parameters A}
    {l α : ℝ}

/-- Measures in the atlas estimate.
Include the invariant measure as well as all normalized arcs. -/
def AtlasArcs (B : ∀ U ∈ P.s, MeasuredBox μ U) (l T : ℝ) (ξ : Measure M) :=
  ξ = μ ∨ ∃ U, ∃ hU : U ∈ P.s, ArcRange U (B U hU).ν l T ξ

variable [IsFiniteMeasure μ]

/-- One exponent range, coefficient and rate for the atlas. -/
theorem atlas_arcs_decay (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (ha : 0 < α) (hl : 0 < l) (T : ℝ) : ChartDecay A μ α (AtlasArcs B l T) := by
  classical
  obtain ⟨d,hd,h⟩ := atlas_decay B hp he hμ ha
  intro F H hF hn
  obtain ⟨ε,hε,hg⟩ := finite_decay (P := fun i : P.s => ArcRange i.val (B i.val i.property).ν l T)
    Finset.univ F (fun i _ => box_cover_decay B i.property hd ha h hl T F H hF hn)
  obtain ⟨u,hu,hw⟩ := exponential hp he hμ (covered_product B) ha hF hn
  refine ⟨min ε u,lt_min hε hu,?_⟩
  intro ρ hρ
  obtain ⟨D,c,hD,hc,h₁⟩ := hg ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨E,e,hE,he',h₂⟩ := hw ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩
  refine ⟨max D E,min c e,hD.trans_le (le_max_left _ _),lt_min hc he',?_⟩
  rintro ξ (rfl|⟨U,hU,hξ⟩)
  · intro t ht
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (future A F ρ t) ξ from moment_integrable A (hF.continuous ha) ρ t)
      (ae_of_all _ fun _ => (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((h₂ t ht).trans ?_)
    exact mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht))
      (exp_pos _).le (hE.le.trans (le_max_right _ _))
  exact h₁.weaken hD (le_max_left _ _) (min_le_left _ _) ξ
    ⟨⟨U,hU⟩,Finset.mem_univ _,hξ⟩

end

end Flows.Anosov.Visits
