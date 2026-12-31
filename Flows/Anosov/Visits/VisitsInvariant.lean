module

public import Flows.Anosov.Visits.VisitsAverage

/-! # Flow invariance of the limiting mean -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] {μ : Measure M} {u : ℕ → ℝ} {g : M → ℝ}

/-- Ergodicity for the flow.
Permit an exceptional null set for each fixed time. -/
def Ergodic (A : Flow M) (μ : Measure M) : Prop :=
  ∀ s, NullMeasurableSet s μ → (∀ t, ∀ᵐ x ∂μ, A.act t x ∈ s ↔ x ∈ s) →
    μ s = 0 ∨ μ sᶜ = 0

/-- Invariance from additivity.
Compare displaced time means for each fixed shift. -/
theorem additive_invariant (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : AdditiveTime A F) (hb : ∀ x, |F x| ≤ B) (hp : ∀ n, 0 < u n)
    (hu : Tendsto u atTop atTop)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (g x))) (s : ℝ) :
    ∀ᵐ x ∂μ, g (A.act s x) = g x := by
  filter_upwards [hg,(ht s).quasiMeasurePreserving.ae hg] with x hx hy
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (hy.sub hx) (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have hh : Tendsto (fun n => (u n)⁻¹ * (B*|s| + B*|s|)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hu).mul_const (B*|s| + B*|s|)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  simp only [mean,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (hp n))]
  exact mul_le_mul_of_nonneg_left (hF.shift hb s (u n) x) (inv_pos.mpr (hp n)).le

/-- Invariance for continuous observables.
Apply invariance of additive means. -/
theorem invariant (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) (hp : ∀ n, 0 < u n)
    (hu : Tendsto u atTop atTop)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (g x))) (s : ℝ) :
    ∀ᵐ x ∂μ, g (A.act s x) = g x :=
  additive_invariant ht (total_add A hF) hb hp hu hg s

variable [IsFiniteMeasure μ]

/-- Value of an invariant function.
Identify an invariant integrable function with its integral almost everywhere. -/
theorem Ergodic.constant (he : Ergodic A μ) (hμ : μ univ = 1) (hg : Integrable g μ)
    (hi : ∀ t, ∀ᵐ x ∂μ, g (A.act t x) = g x) :
    ∀ᵐ x ∂μ, g x = ∫ y, g y ∂μ := by
  let b := ∫ y, g y ∂μ
  let S := {x | g x ≤ b}
  have hs : NullMeasurableSet S μ := nullMeasurableSet_le hg.aemeasurable aemeasurable_const
  have hb : (∫ _ : M, b ∂μ) = b := by
    rw [integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul]
  have ht (t) : ∀ᵐ x ∂μ, A.act t x ∈ S ↔ x ∈ S :=
    (hi t).mono fun _ hx => by simp only [S,mem_ofPred_eq,hx]
  rcases he S hs ht with h|h
  · have hr : (fun _ => b) ≤ᵐ[μ] g := by
      filter_upwards [compl_mem_ae_iff.mpr h] with x hx
      exact (not_le.mp (show ¬ g x ≤ b from hx)).le
    exact ((integral_eq_iff_of_ae_le (integrable_const _) hg hr).mp hb).symm
  exact (integral_eq_iff_of_ae_le hg (integrable_const b) (mem_ae_iff.mpr h)).mp hb.symm

variable [BorelSpace M]

/-- Sequence of Borel means.
Identify the subsequential limit using invariance at all times. -/
theorem borel_sequence (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Measurable F) (hb : ∀ x, |F x| ≤ B) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (∫ y, F y ∂μ)) := by
  obtain ⟨g,v,hp,hv,hg⟩ := borel_subsequence ht hF hb
  have hi : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have h := he.constant hμ hi (additive_invariant ht (borel_add hF hb A) hb hp hv hg)
  have hu := tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (borel_mean hF A (hp n).le).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le (mean_bound A hb (hp n) x)) hg
  have hm : (∫ y, F y ∂μ) = ∫ y, g y ∂μ := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr ?_) hu
    intro n
    exact (borel_integral ht hF hb (hp n)).symm
  refine ⟨v,hp,hv,?_⟩
  filter_upwards [hg,h] with x hx he'
  rwa [hm,← he']

/-- Sequence of continuous means.
Specialize to continuous observables. -/
theorem ergodic_sequence (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (∫ y, F y ∂μ)) :=
  borel_sequence ht he hμ hF.measurable hb

end Flows.Anosov.Visits
