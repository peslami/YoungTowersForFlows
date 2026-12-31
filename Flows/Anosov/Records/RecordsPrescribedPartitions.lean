module

public import Flows.Anosov.Records.RecordsDistinguished

/-! # Estimates on given partitions -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {δ L : ℝ}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}

/-- Prescribed partitions.
Apply the terminal estimates after fixing the initial partition. -/
theorem prescribed_partitions
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) (T : ℝ) :
    ∃ e r H : ℝ, 0 < e ∧ 0 < r ∧ 0 < H ∧
    ∀ l > 0, 2*l ≤ r → ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ, |t| ≤ T →
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let γ := A.act t ∘ arc U x y
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      A.UnstableSegment γ I.left I.right ∧
      ∀ K : ℕ, 0 < K → ∀ b > 0,
      ∃ b₁ D C c : ℝ, b ≤ b₁ ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
        ∀ F : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l,
          Nonempty (CellPairs F P P' U a d (l/H) (d-a) K) ∧
            Estimates v δ b b₁ D C c ν γ F := by
  obtain ⟨hv,H₀,hF⟩ := divergence_holder v hd
  obtain ⟨ε,k,hε,hk,h⟩ := cell_tests B hp he hμ v hv one_pos hF hm hδ T
  obtain ⟨s,r,H,hs',hr,hH,g⟩ := phased_pairs T P P' hs hn hε
  obtain ⟨s',hs'',hg⟩ := short_rectangles P.s P.nonempty hr
  refine ⟨min s s',r,H,lt_min hs' hs'',hr,hH,?_⟩
  intro l hl hl' U hu hL t ht I x y a d p q had hpq hpq' hx hy hi hj hi' hj' γ ν
  have ha := reference_segment
    (hg U hu x y I.left I.right (Icc a d) hx hy hi hj
      (hi'.trans (ball_subset_ball (min_le_right _ _)))
      (hj'.trans (ball_subset_ball (min_le_right _ _)))) I.lt
  have hγ : A.UnstableSegment γ I.left I.right := ha.transport t
  obtain ⟨ρ,D₀,c,E,hρ,hD₀,hc,hE,g'⟩ := h (l/H) (div_pos hl hH)
  let G := B U hu
  let := G.first
  let := G.second
  let := G.finite
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hσ := assigned_positive G.vertical hpq (hpq'.trans hj) Ioo_subset_Icc_self
  have hk' := mul_pos hk (div_pos G.density.lower G.density.upper)
  refine ⟨hγ,?_⟩
  intro K hK b hb
  obtain ⟨b₁,D,C,hb₁,hD,hC,gu⟩ := uniform_estimates v hv one_pos hF hl hb hδ.le hK
    hρ.1 hk' hD₀ hc hE
  refine ⟨b₁,D,C,c,hb₁,hD,hC,hc,?_⟩
  intro F
  obtain ⟨R,hw⟩ := g U hu hL t ht I x y a d l had hx hy hi hj
    (hi'.trans (ball_subset_ball (min_le_left _ _)))
    (hj'.trans (ball_subset_ball (min_le_left _ _))) hl' ha K F
  refine ⟨⟨R⟩,gu I γ hγ F ν ?_⟩
  intro n Q hq
  have hs' : Q.labels ⊆ I.closed := ((F.atBlock n).sub _ hq).trans Ico_subset_Icc_self
  have hh := g' U hu x y a d t (hi hx) hy ht (K*n) Q (R.get n Q hq).forward
    (R.get n Q hq).onCell (hw n Q hq)
  exact hh.first G.density hk hs' (hi.trans (inner_labels U))
    ((hpq'.trans hj).trans (inner_labels U)) measurableSet_Icc measurableSet_Icc hσ
    fun z hz => (hγ.smooth z (hs' hz)).continuousAt.continuousWithinAt

end Flows.Anosov.Records
