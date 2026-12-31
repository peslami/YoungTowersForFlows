module

public import Flows.Anosov.RelativeMotion.RelativeArcBoxes

/-! # Circuit time bounded by stable length -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {δ : ℝ}

/-- Uniform circuit estimate.
Use one constant over all inner disks in the atlas. -/
theorem Parameters.rectangle_time (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q ≤ exp (-δ))
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0)
    {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ R : TestArc P, R.s = 0 → Icc R.a R.b ⊆ ball R.y ε →
      ∀ x, ¬ R.ForwardWitness h δ x) :
    ∃ L > 0, ∀ U ∈ P.s, ∀ u ∈ ball (0:ℝ) U.r, ∀ v ∈ ball (0:ℝ) U.r, u ≤ v →
      ∀ z ∈ ball (0:ℝ) U.r, ∀ t ∈ ball (0:ℝ) U.r, z < t →
      |(A.coefficients U.b).time u v z t| ≤ L * (t-z) := by
  obtain ⟨σ,hσ,hf⟩ := P.arc_control h hd hq hB hp he hμ hn
  have bound (U : P.s) : ∃ L > 0,
      ∀ u ∈ ball (0:ℝ) U.val.r, ∀ v ∈ ball (0:ℝ) U.val.r, u ≤ v →
      ∀ z ∈ ball (0:ℝ) U.val.r, ∀ t ∈ ball (0:ℝ) U.val.r, z < t →
      |(A.coefficients U.val.b).time u v z t| ≤ L * (t-z) := by
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min U.val.pos (lt_min hσ hε))
    obtain ⟨L,hL,hl⟩ := hf U.val U.property r hr
    refine ⟨L,hL,?_⟩
    intro u hu v hv huv z hz t ht hzt
    refine extend_time hu hv hr ?_ hz ht hzt
    intro a ha b hb hab hd'
    obtain ⟨R,hR,hs,hJ,hI,ha',hb',p,hp',q,hq',hpq⟩ :=
      P.comparison_arc U.property ha hb hab hr (lt_min_iff.mp hr').1 (lt_min_iff.mp hr').2 hd'
    have hu' : u ∈ R.I := hI.symm ▸ hu
    have hv' : v ∈ R.I := hI.symm ▸ hv
    exact hl R hR hs (hJ.trans (ball_subset_ball (min_le_left _ _)))
      (hw R hs (hJ.trans (ball_subset_ball (min_le_right _ _))))
      p hp' q hq' hpq u hu' v hv' huv a ha' b hb' hab
  choose L hL hU using bound
  obtain ⟨W,hW⟩ := P.nonempty
  obtain ⟨W,_,hW⟩ := Finset.exists_max_image (Finset.univ : Finset P.s) L
    ⟨⟨W,hW⟩,Finset.mem_univ _⟩
  refine ⟨L W,hL W,?_⟩
  intro U hu u hi v hj huv z hz t ht hzt
  exact (hU ⟨U,hu⟩ u hi v hj huv z hz t ht hzt).trans
    (mul_le_mul_of_nonneg_right (hW _ (Finset.mem_univ _)) (sub_nonneg.mpr hzt.le))

end Flows.Anosov.Relative
