module

public import Flows.Anosov.Records.RecordsFirstMarginal
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # Partitions of the distinguished reference arc -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {δ b L : ℝ}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}

/-- Uniform partitions.
Choose the block length and the atlas width independently of the initial level. -/
theorem uniform_partitions
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) (T : ℝ) :
    ∃ (K : ℕ) (e H : ℝ), 0 < K ∧ (∀ p, 2 < A.un K p) ∧ 0 < e ∧ 0 < H ∧
    ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T →
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let γ := A.act t ∘ arc U x y
      let l := I.width (A.arcCoord γ I.left)
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      A.UnstableSegment γ I.left I.right ∧ 0 < l ∧
      ∃ (F : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l),
        Nonempty (CellPairs F P P' U a d (l/H) (d-a) K) ∧
        ∀ b > 0, ∃ b₁ D C c : ℝ, b ≤ b₁ ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
          Estimates v δ b b₁ D C c ν γ F := by
  obtain ⟨hv,H₀,hF⟩ := divergence_holder v hd
  obtain ⟨ε,k,hε,hk,h⟩ := cell_tests B hp he hμ v hv one_pos hF hm hδ T
  obtain ⟨K,e,H,hK,hk',he',hH,g⟩ := phased_partitions T P P' hs hn hε
  refine ⟨K,e,H,hK,hk',he',hH,?_⟩
  intro U hu hL t ht I x y a d p q had hpq hpq' hx hy hi hj hi' hj' γ l ν
  obtain ⟨hγ,hl,F,R,hw⟩ := g U hu hL t ht I x y a d had hx hy hi hj hi' hj'
  obtain ⟨ρ,D₀,c,E,hρ,hD₀,hc,hE,g'⟩ := h (l/H) (div_pos hl hH)
  let G := B U hu
  let := G.first
  let := G.second
  let := G.finite
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hσ := assigned_positive G.vertical hpq (hpq'.trans hj) Ioo_subset_Icc_self
  have hg := mul_pos hk (div_pos G.density.lower G.density.upper)
  refine ⟨hγ,hl,F,⟨R⟩,?_⟩
  intro b hb
  obtain ⟨b₁,D,C,hb₁,hD,hC,gu⟩ := uniform_estimates v hv one_pos hF hl hb hδ.le hK
    hρ.1 hg hD₀ hc hE
  refine ⟨b₁,D,C,c,hb₁,hD,hC,hc,gu I γ hγ F ν ?_⟩
  intro n Q hq
  have hs' : Q.labels ⊆ I.closed := ((F.atBlock n).sub _ hq).trans Ico_subset_Icc_self
  have hh := g' U hu x y a d t (hi hx) hy ht (K*n) Q (R.get n Q hq).forward
    (R.get n Q hq).onCell (hw n Q hq)
  exact hh.first G.density hk hs' (hi.trans (inner_labels U))
    ((hpq'.trans hj).trans (inner_labels U)) measurableSet_Icc measurableSet_Icc hσ
    fun z hz => (hγ.smooth z (hs' hz)).continuousAt.continuousWithinAt

/-- For Lemma 15.1. Distinguished partitions.
Fix the initial level in the preceding construction. -/
theorem distinguished_partitions
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) (hb : 0 < b) (T : ℝ) :
    ∃ (K : ℕ) (e H : ℝ), 0 < K ∧ (∀ p, 2 < A.un K p) ∧ 0 < e ∧ 0 < H ∧
    ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T →
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let γ := A.act t ∘ arc U x y
      let l := I.width (A.arcCoord γ I.left)
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      A.UnstableSegment γ I.left I.right ∧ 0 < l ∧
      ∃ (F : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l),
        Nonempty (CellPairs F P P' U a d (l/H) (d-a) K) ∧
        ∃ b₁ D C c : ℝ, b ≤ b₁ ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
          Estimates v δ b b₁ D C c ν γ F := by
  obtain ⟨K,e,H,hK,hk',he',hH,g⟩ := uniform_partitions hs hn B hp he hμ v hd hm hδ T
  refine ⟨K,e,H,hK,hk',he',hH,?_⟩
  intro U hu hL t ht I x y a d p q had hpq hpq' hx hy hi hj hi' hj'
  obtain ⟨hγ,hl,F,R,hg⟩ := g U hu hL t ht I x y a d p q had hpq hpq' hx hy hi hj hi' hj'
  exact ⟨hγ,hl,F,R,hg b hb⟩

end Flows.Anosov.Records
