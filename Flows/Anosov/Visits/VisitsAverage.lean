module

public import Flows.Anosov.Visits.VisitsBorelIntegral
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Mean ergodic theorem for orbit integrals -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
local notation "H" => Lp ℝ 2 μ

/-- Time-one composition.
Act on square integrable functions by time-one composition. -/
def step (ht : ∀ t, MeasurePreserving (A.act t) μ μ) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (A.act 1) (ht 1) : H →ₗᵢ[ℝ] H).toContinuousLinearMap

omit [BorelSpace M] in
/-- Composition representatives.
Identify the operator on representatives almost everywhere. -/
theorem step_ae (ht : ∀ t, MeasurePreserving (A.act t) μ μ) (f : H) :
    ⇑(step ht f) =ᵐ[μ] ⇑f ∘ A.act 1 :=
  Lp.coeFn_compMeasurePreserving f (ht 1)

omit [BorelSpace M] in
/-- Iterated composition.
Use invariance to transport the exceptional sets. -/
theorem step_iterate (ht : ∀ t, MeasurePreserving (A.act t) μ μ) (f : H) (n : ℕ) :
    ⇑((step ht)^[n] f) =ᵐ[μ] ⇑f ∘ A.act n := by
  induction n with
  | zero => simp [Function.comp_def,A.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [step_ae ht ((step ht)^[n] f),(ht 1).quasiMeasurePreserving.ae ih]
      with x hx hy
    simp only [Function.comp_apply,Nat.cast_succ] at *
    rw [hx,hy,A.add]

omit [BorelSpace M] in
/-- Sums of additive integrals.
Collect the unit intervals into one orbit integral. -/
theorem additive_sum (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : AdditiveTime A F) {f : H} (hf : ⇑f =ᵐ[μ] total A F 1) (n : ℕ) :
    ⇑(birkhoffSum (step ht) id n f) =ᵐ[μ] total A F n := by
  induction n with
  | zero =>
    rw [birkhoffSum_zero_apply]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa [total] using hx
  | succ n ih =>
    rw [birkhoffSum_succ_apply,id_eq]
    filter_upwards [Lp.coeFn_add (birkhoffSum (step ht) id n f) ((step ht)^[n] f),
      ih,step_iterate ht f n,(ht n).quasiMeasurePreserving.ae hf] with x h₁ h₂ h₃ h₄
    simp only [Pi.add_apply,Function.comp_apply] at *
    rw [h₁,h₂,h₃,h₄,Nat.cast_succ,hF]

omit [BorelSpace M] in
/-- Sums for continuous functions.
Apply the unit interval decomposition. -/
theorem sum_ae (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) {f : H} (hf : ⇑f =ᵐ[μ] total A F 1) (n : ℕ) :
    ⇑(birkhoffSum (step ht) id n f) =ᵐ[μ] total A F n :=
  additive_sum ht (total_add A hF) hf n

omit [BorelSpace M] in
/-- Means of additive integrals.
Normalize sums of unit interval integrals. -/
theorem additive_average (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : AdditiveTime A F) {f : H} (hf : ⇑f =ᵐ[μ] total A F 1) (n : ℕ) :
    ⇑(birkhoffAverage ℝ (step ht) id n f) =ᵐ[μ] mean A F n := by
  unfold birkhoffAverage
  filter_upwards [Lp.coeFn_smul ((n:ℝ)⁻¹) (birkhoffSum (step ht) id n f),additive_sum ht hF hf n]
    with x hw he
  rw [hw,Pi.smul_apply,smul_eq_mul,he]
  rfl

omit [BorelSpace M] in
/-- Means for continuous functions.
Apply the additive identity to the continuous case. -/
theorem average_ae (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) {f : H} (hf : ⇑f =ᵐ[μ] total A F 1) (n : ℕ) :
    ⇑(birkhoffAverage ℝ (step ht) id n f) =ᵐ[μ] mean A F n :=
  additive_average ht (total_add A hF) hf n

/-- Convergent subsequence for Borel functions.
Pass from convergence in square mean to almost everywhere convergence. -/
theorem borel_subsequence [IsFiniteMeasure μ] (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ B) :
    ∃ (g : H) (u : ℕ → ℝ), (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (g x)) := by
  have hm : MemLp (total A F 1) 2 μ := by
    refine (memLp_const B).mono' (borel_total hF A zero_le_one).aestronglyMeasurable ?_
    filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_one,mul_one] using total_bound A hb 1 x
  let f := hm.toLp _
  have hu : ‖step ht‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    exact ((Lp.compMeasurePreservingₗᵢ ℝ _ (ht 1) : H →ₗᵢ[ℝ] H).norm_map u).le
  have h := (step ht).tendsto_birkhoffAverage_orthogonalProjection hu f
  obtain ⟨ns,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let g : H := ((step ht).eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto f
  have h₀ : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨g,fun n => (ns (n+1):ℝ),fun n => Nat.cast_pos.mpr
    (show 0 < ns (n+1) from (Nat.zero_le (ns n)).trans_lt (hn (Nat.lt_succ_self n))),
    tendsto_natCast_atTop_atTop.comp (hn.tendsto_atTop.comp h₀),?_⟩
  filter_upwards [ha,ae_all_iff.mpr (fun n => additive_average ht (borel_add hF hb A) hm.coeFn_toLp n)] with x hx he
  exact (hx.comp h₀).congr (fun n => he (ns (n+1)))

/-- Subsequence for continuous functions.
Use the bounded Borel result. -/
theorem subsequence [IsFiniteMeasure μ] (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hF : Continuous F) (hb : ∀ x, |F x| ≤ B) :
    ∃ (g : H) (u : ℕ → ℝ), (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 (g x)) :=
  borel_subsequence ht hF.measurable hb

end Flows.Anosov.Visits
