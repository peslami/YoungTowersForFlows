module

public import Flows.Anosov.Sections.SectionCutoffStar
public import Flows.Anosov.Sections.SectionDense

/-! # Choosing a center before the discount -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open Manifold
open scoped NNReal Topology
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Scales

omit [MeasurableSpace M] [BorelSpace M] in
/-- Monotonicity in the discount. -/
theorem discount_mono {F : M → ℝ} (hf : Continuous F) {u v : ℝ} (hu : u ≤ v) (x : M) :
    improper A (signed F v true) x ≤ improper A (signed F u true) x := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have h (a : ℝ) : Continuous (fun s => signed F a true (A.act s x)) :=
    (hf.comp (A.joint.comp (continuous_id.prodMk continuous_const))).sub continuous_const
  exact intervalIntegral.integral_mono ht ((h v).intervalIntegrable _ _)
    ((h u).intervalIntegrable _ _) fun _ => sub_le_sub_left hu _

/-- Admissible center.
Finiteness is simultaneous for all permissible discounts. -/
def Center (μ : Measure M) {V : Volume M} (v : Reference A V) (p : M) : Prop :=
  (∀ t, 0 < t → A.act t p ≠ p) ∧
  ∀ δ, Regime (∫ x, divergence v x ∂μ) δ →
    improper A (signed (divergence v) δ true) p ≠ ∞

/-- A full set independent of the atlas discount. -/
theorem centers_ae [Measure.IsOpenPosMeasure μ] {V : Volume M} (v : Reference A V)
    (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hw : ∀ p, Nonempty (ProductChart A μ p)) : ∀ᵐ p ∂μ, Center μ v p := by
  let := A.compact
  obtain ⟨_,B,hB⟩ := divergence_holder v hd
  have hc := hB.continuous one_pos
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h (δ : ℝ) : ∀ᵐ p ∂μ, Regime (∫ x, divergence v x ∂μ) δ →
      improper A (signed (divergence v) δ true) p ≠ ∞ := by
    by_cases hm : Regime (∫ x, divergence v x ∂μ) δ
    · have hg := signed_holder hB δ true
      obtain ⟨τ,C,hτ,_,hC⟩ := global_power hp he hμ hw one_pos hg
        (signed_negative hμ hi hm true (.inl rfl))
      exact (improper_finite A (hg.continuous one_pos) hτ hC).mono fun _ ht _ => ht.ne
    exact ae_of_all _ fun _ hu => (hm hu).elim
  filter_upwards [ae_nonperiodic he,h 0,ae_all_iff.mpr (fun n : ℕ => h (1/(n+1:ℝ)))]
    with x hx h₀ hs
  refine ⟨hx,?_⟩
  rintro δ (⟨hm,rfl⟩|⟨hm,hδ⟩)
  · exact h₀ (.inl ⟨hm,rfl⟩)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  exact ((discount_mono (A := A) hc hn.le x).trans_lt
    (lt_top_iff_ne_top.mpr (hs n (.inr ⟨hm,by positivity⟩)))).ne
