module

public import Flows.Anosov.Records.RecordsBothDisplacements
public import Flows.Anosov.Scales.ScalesCases
public import Flows.Anosov.Scales.ScalesExchangeParameters
public import Flows.Anosov.Scales.ScalesSublevelDisplacements

/-! # Choice of the cutoff and the witnesses -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Flows Visits Transverse Real Filter
open scoped ENNReal NNReal Topology
variable [MeasurableSpace M] {μ : Measure M} {V : Volume M} {δ L : ℝ}
    {P : Parameters A} {P' : Parameters A.backward}

/-- Cutoff displacements.
Specify the estimates for the corrected visit function. -/
def CutoffDisplacements (v : Reference A V) (δ L : ℝ) (P : Parameters A)
    (B : ∀ U ∈ P.s, MeasuredBox μ U) :=
  ∀ T : ℝ, ∃ e > 0, ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ,
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      |t+(outer_origin U).u x y| ≤ T →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let F := signed (divergence v) δ true
      let γ := fun r => strong (outer_origin U) ((r,y),t)
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      let σ := secondMarginal (B U hU).m I.closed (Icc p q) (Icc p q)
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ c ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
      tsupport χ ⊆ U.core →
      let X := fun r => (U.b r).1.1
      let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal c})
      IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
        (Z ⊆ interior I.closed → ∀ a₀ > 0, a₀ < (∫ p, visits A F χ φ p ∂μ)/3 →
          Displacements (A.coefficients U.b).time I.closed (Icc a d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a₀ ε γ))

/-- Width in a ball.
Bound the length by twice the radius. -/
theorem width_in_ball {a d y e : ℝ} (ha : a < d)
    (hi : Icc a d ⊆ ball y (e/3)) : d-a < e := by
  have h := mem_ball.mp (hi (left_mem_Icc.mpr ha.le))
  have k := mem_ball.mp (hi (right_mem_Icc.mpr ha.le))
  rw [Real.dist_eq,abs_lt] at h k
  linarith

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- Negative mean.
Apply the sublevel estimate without a discount. -/
theorem negative_displacements
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) < 0) (hf : Carries P v 0) :
    CutoffDisplacements v 0 L P B := by
  obtain ⟨l,hl,g⟩ := sublevel_displacements v hd hf B hp he hμ hm
  intro T
  refine ⟨l/3,by positivity,?_⟩
  intro U hU _ t I x y a d p q had hpq hj _ _ hy hI hJ _ hj' F γ ν σ K φ hφ h₀
  exact g U hU I.left I.right p q a d I.lt hpq had hI hJ hj (width_in_ball had hj')
    y hy t K φ hφ h₀

variable [Measure.IsOpenPosMeasure μ]

/-- Witness alternatives.
Separate rigidity in either direction from the two witness case. -/
theorem witness_cases (hs : Exchanged P P') (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ)
    (he₁ : P.q * exp (2*δ) < 1) (he₂ : P'.q * exp (2*δ) < 1) :
    NoWitness P v δ ∨
    ((∫ x, divergence v x ∂μ) = 0 ∧ 0 < δ ∧ NoWitness P' (reverse_reference v) δ) ∨
    CutoffDisplacements v δ L P B := by
  have hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U) := fun U hU => ⟨B U hU⟩
  rcases cases_of_mean P P' v hd he₁ he₂ hB (hs.measured hB) hp he hμ hm with
    h|⟨hm',rfl,hf⟩|⟨hm',hδ,hf,hg⟩
  · exact Or.inl h
  · exact Or.inr (.inr (negative_displacements B hp he hμ v hd hm' hf))
  rcases hg with h|h
  · exact Or.inr (.inl ⟨hm',hδ,h⟩)
  exact Or.inr (.inr (both_displacements hs.1 hn B hp he hμ v hd hm' hδ he₁ he₂ hf h))

variable {U : Passage.Box A} {p : M}

/-- Core reference time.
Read the time coordinate relative to the strong unstable origin. -/
def referenceTime (U : Passage.Box A) (p : M) :=
  (U.b p).2 - (outer_origin U).u (U.b p).1.1 (U.b p).1.2

omit [MeasurableSpace M] [BorelSpace M] in
/-- Representation in the core.
Use the box coordinates to identify the point. -/
theorem through_core (hp : p ∈ U.core) :
    let x := (U.b p).1.1
    let y := (U.b p).1.2
    let t := referenceTime U p
    x ∈ ball (0:ℝ) U.r ∧ y ∈ ball (0:ℝ) U.r ∧
      |t+(outer_origin U).u x y| ≤ 1 ∧ strong (outer_origin U) ((x,y),t) = p := by
  intro x y t
  have hw : U.b p ∈ ball (0:Coordinates) U.r := hp.2
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hw
  have hx := max_lt_iff.mp (max_lt_iff.mp hw).1
  have hs := (max_lt_iff.mp hw).2
  have ht : t+(outer_origin U).u x y = (U.b p).2 := sub_add_cancel _ _
  refine ⟨hx.1,hx.2,?_,?_⟩
  · change dist (U.b p).2 (0:ℝ) < U.r at hs
    rw [Real.dist_eq,sub_zero] at hs
    rw [ht]
    exact hs.le.trans U.size
  change A.act t (A.act ((outer_origin U).u x y) (disk U.b (x,y))) = p
  rw [A.add,ht]
  exact (U.adapted.2.2.2.1 _ _ (U.b.map_source hp.1)).symm.trans (U.b.left_inv hp.1)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Common discount.
Choose the discount below the prescribed threshold for both directions. -/
theorem choose_discount (P : Parameters A) (P' : Parameters A.backward)
    {m r : ℝ} (hm : m ≤ 0) (hr : 0 < r) :
    ∃ δ < r, Regime m δ ∧ P.q * exp (2*δ) < 1 ∧ P'.q * exp (2*δ) < 1 := by
  rcases hm.eq_or_lt with h|h
  · have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, P.q * exp (2*δ) < 1 ∧ P'.q * exp (2*δ) < 1 :=
      (discounts P P').filter_mono nhdsWithin_le_nhds
    have hl : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hδ',hs⟩ := (hl.and (hp.and hd)).exists
    exact ⟨δ,hδ,Or.inr ⟨h,hδ'⟩,hs⟩
  exact ⟨0,hr,Or.inl ⟨h,rfl⟩,(discounts P P').self_of_nhds⟩

/-- Cutoff or rigidity.
Obtain the corrected estimate or the rigidity alternative. -/
theorem cutoff_or_rigidity
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) ≤ 0) {r : ℝ} (hr : 0 < r) :
    ∃ (P : Parameters A) (P' : Parameters A.backward)
      (t : Finset (Passage.Box A)) (L δ : ℝ), 0 < L ∧ t ⊆ P.s ∧
      (∀ U ∈ t, L ≤ U.r) ∧ (∀ p : M, ∃ U ∈ t, p ∈ U.core) ∧
      Narrow P.s L ∧ Exchanged P P' ∧ δ < r ∧ Regime (∫ x, divergence v x ∂μ) δ ∧
      P.q * exp (2*δ) < 1 ∧ P'.q * exp (2*δ) < 1 ∧
      (NoWitness P v δ ∨
        ((∫ x, divergence v x ∂μ) = 0 ∧ 0 < δ ∧ NoWitness P' (reverse_reference v) δ) ∨
        ∀ B : ∀ U ∈ P.s, MeasuredBox μ U, CutoffDisplacements v δ L P B) := by
  obtain ⟨P,P',t,L,hL,ht,hl,hcover,hn,hs⟩ := exchanged_cover A
  obtain ⟨δ,hδ,hr',h₁,h₂⟩ := choose_discount P P' hm hr
  refine ⟨P,P',t,L,δ,hL,ht,hl,hcover,hn,hs,hδ,hr',h₁,h₂,?_⟩
  apply or_iff_not_imp_left.mpr
  intro hf
  apply or_iff_not_imp_left.mpr
  intro hg B
  exact ((witness_cases hs hn B hp he hμ v hd hr' h₁ h₂).resolve_left hf).resolve_left hg

end Flows.Anosov.Records
