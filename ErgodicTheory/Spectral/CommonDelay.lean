module

public import ErgodicTheory.Spectral.TimeSquare

/-! # A common delay for finitely many correlations

The mean of the sum of the squared correlations tends to zero.
Choose a single time on a late interval where the sum is small.
The indices of the two families vary separately. -/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Flows.Framework.TimeMeans
variable {I J : Type*} [Finite I] [Finite J] {ε : ℝ}

/-- Selection from a late interval.
A finite family of continuous functions with vanishing square
means has arbitrarily late times of simultaneous smallness.
The family may be empty. -/
theorem finite_time (a : I → ℝ → ℝ) (hc : ∀ i, Continuous (a i))
    (hl : ∀ i, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in T..2*T, |a i t|^2) atTop (𝓝 0))
    (D₀ : ℝ) (he : 0 < ε) : ∃ D, D₀ ≤ D ∧ ∀ i, |a i D| ≤ ε := by
  let _ := Fintype.ofFinite I
  let f := fun i t => |a i t|^2
  have hf (i) : Continuous (f i) := (hc i).abs.pow 2
  let F := fun t => ∑ i, f i t
  have hF : Continuous F := continuous_finsetSum _ (fun i _ => hf i)
  have hL : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in T..2*T, F t) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (f := fun i (T : ℝ) => T⁻¹ * ∫ t in T..2*T, f i t)
      (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => hl i)
    rw [Finset.sum_const_zero] at ht
    refine ht.congr' (Eventually.of_forall fun T => ?_)
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := f)
      (fun i _ => (hf i).intervalIntegrable _ _),Finset.mul_sum]
  obtain ⟨T,ht,hD,hsmall⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop D₀).and (hL.eventually_lt_const (sq_pos_of_pos he)))).exists
  have hh : ∃ t ∈ Icc T (2*T), F t < ε^2 := by
    by_contra! hn
    have hg := intervalIntegral.integral_mono_on (μ := volume) (show T ≤ 2*T by linarith)
      (continuous_const (y := ε^2) |>.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) hn
    rw [intervalIntegral.integral_const,smul_eq_mul,show 2*T-T = T by ring] at hg
    exact hsmall.not_ge ((le_inv_mul_iff₀ ht).mpr hg)
  obtain ⟨t,ht,hg⟩ := hh
  refine ⟨t,hD.trans ht.1,?_⟩
  intro i
  have hle : |a i t|^2 ≤ F t :=
    Finset.single_le_sum (f := fun j => f j t) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ : BorelFlow X} {hp : ∀ t, MeasurePreserving (ψ.act t) μ μ}
local notation "L" => Lp ℝ 2 μ

/-- Continuity of real correlations.
Take the real part of the complex inner product after lifting
the two real observables. -/
theorem continuous_correlation (hc : ContinuousAction hp) (f g : L) :
    Continuous fun t => ∫ x, f x * g (ψ.act t x) ∂μ := by
  have hh := Complex.continuous_re.comp
    ((continuous_const (y := liftReal f)).inner (𝕜 := ℂ) (hc (liftReal g)))
  refine hh.congr ?_
  intro t
  rw [Function.comp_apply,real_inner hp (liftReal_eq _) (liftReal_eq _),Complex.ofReal_re]

variable [IsFiniteMeasure μ]

/-- One delay for two finite families.
Take the product of the two index sets before choosing the
delay. Each final observable has integral zero. -/
theorem common_delay (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp)
    (f : I → L) (g : J → L) (hg : ∀ j, (∫ x, g j x ∂μ) = 0)
    (D₀ : ℝ) (hε : 0 < ε) :
    ∃ D, D₀ ≤ D ∧ ∀ i j, |∫ x, f i x * g j (ψ.act D x) ∂μ| ≤ ε := by
  let a := fun p : I × J => fun t => ∫ x, f p.1 x * g p.2 (ψ.act t x) ∂μ
  have hl (p) : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in T..2*T, |a p t|^2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [initialBall hc he (g p.2) (hg p.2) ‖f p.1‖ δ hδ] with T hT
    rw [Real.dist_eq,sub_zero]
    exact hT _ le_rfl
  obtain ⟨D,hD,hsmall⟩ := finite_time a
    (fun p => continuous_correlation hc (f p.1) (g p.2)) hl D₀ hε
  exact ⟨D,hD,fun i j => hsmall (i,j)⟩

/-- Centering the final observable.
For a measure of mass one, subtracting the integral gives a
centered test. This preserves each correlation against every
centered initial observable. -/
theorem center_final (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ) (hμ : μ univ = 1)
    (g : L) : ∃ v : L, (∫ x, v x ∂μ) = 0 ∧ ∀ f : L, (∫ x, f x ∂μ) = 0 →
      ∀ t, (∫ x, f x * v (ψ.act t x) ∂μ) = ∫ x, f x * g (ψ.act t x) ∂μ := by
  let b := ∫ x, g x ∂μ
  have hg := Lp.memLp g
  have hv : MemLp (fun x => g x - b) 2 μ := hg.sub (memLp_const _)
  refine ⟨hv.toLp _,?_,?_⟩
  · rw [integral_congr_ae hv.coeFn_toLp,integral_sub (hg.integrable (by norm_num))
      (integrable_const _),integral_const,Measure.real_def,hμ,ENNReal.toReal_one,one_smul]
    exact sub_self _
  intro f hf t
  have hi : Integrable (fun x => f x * g (ψ.act t x)) μ :=
    (Lp.memLp f).integrable_mul (hg.comp_measurePreserving (hp t))
  calc
    _ = ∫ x, f x * g (ψ.act t x) - f x * b ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hp t).quasiMeasurePreserving.ae hv.coeFn_toLp] with x hx
      rw [hx,mul_sub]
    _ = _ := by
      rw [integral_sub hi (((Lp.memLp f).integrable (by norm_num)).mul_const _),
        integral_mul_const,hf,zero_mul,sub_zero]

/-- Centered initial observables.
Choose the final centered tests independently of the initial
family before applying the simultaneous estimate. -/
theorem common_delay_initial (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp)
    (hμ : μ univ = 1) (f : I → L) (g : J → L) (hf : ∀ i, (∫ x, f i x ∂μ) = 0)
    (D₀ : ℝ) (hε : 0 < ε) :
    ∃ D, D₀ ≤ D ∧ ∀ i j, |∫ x, f i x * g j (ψ.act D x) ∂μ| ≤ ε := by
  choose v hv hcor using fun j => center_final hp hμ (g j)
  obtain ⟨D,hD,hsmall⟩ := common_delay hc he f v hv D₀ hε
  refine ⟨D,hD,fun i j => ?_⟩
  rw [← hcor j (f i) (hf i)]
  exact hsmall i j

/-- For Lemma 7.6. Common delay for representatives.
The exceptional sets of the representatives may depend on
the fixed time and on both indices. -/
theorem common_delay_memLp (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp)
    (hμ : μ univ = 1) (f : I → X → ℝ) (g : J → X → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (h₀ : ∀ i, (∫ x, f i x ∂μ) = 0) (D₀ : ℝ) (hε : 0 < ε) :
    ∃ D, D₀ ≤ D ∧ ∀ i j, |∫ x, f i x * g j (ψ.act D x) ∂μ| ≤ ε := by
  obtain ⟨D,hD,hsmall⟩ := common_delay_initial hc he hμ
    (fun i => (hf i).toLp (f i)) (fun j => (hg j).toLp (g j))
    (fun i => (integral_congr_ae (hf i).coeFn_toLp).trans (h₀ i)) D₀ hε
  refine ⟨D,hD,fun i j => ?_⟩
  have hc' : (∫ x, (hf i).toLp (f i) x * (hg j).toLp (g j) (ψ.act D x) ∂μ) =
      ∫ x, f i x * g j (ψ.act D x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hf i).coeFn_toLp,(hp D).quasiMeasurePreserving.ae
      (hg j).coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [← hc']
  exact hsmall i j

end Flows.Framework.TimeMeans
end
