module

public import Flows.Anosov.Sections.SectionGlobalConstant
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Ergodicity from local products -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework BoundedContinuousFunction
open scoped Topology ENNReal NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ ν : Measure M}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Identification of a constant limit.
The mass factor is retained for restrictions of the invariant measure. -/
theorem integrated_mean {F : M → ℝ} {u : ℕ → ℝ} {B c : ℝ}
    (hp : ∀ t, MeasurePreserving (A.act t) ν ν)
    (hf : Continuous F) (hb : ∀ x, |F x| ≤ B) (ht : ∀ n, 0 < u n)
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 c)) :
    (∫ x, F x ∂ν) = ν.real univ * c := by
  have hl := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n => mean A F (u n)) (f := fun _ => c) (fun _ => B)
    (fun n => (mean_continuous A hf _).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (mean_bound A hb (ht n) x)) h
  simp_rw [fun n => mean_integral hp hf hb (ht n),integral_const,smul_eq_mul] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

/-- An invariant submeasure.
A finite invariant measure absolutely continuous with respect to
the chart measure agrees with it up to the total mass. -/
theorem invariant_multiple [Measure.IsOpenPosMeasure μ]
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (hμ : μ univ = 1)
    (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (hac : ν ≪ μ) :
    ν = ν univ • μ := by
  have hi (f : M → ℝ) (K : ℝ) (hf : HolderControl f 1 K) :
      (∫ x, f x ∂ν) = ν.real univ * ∫ x, f x ∂μ := by
    obtain ⟨c,u,ht,_,h⟩ := constant_mean hp hw one_pos hf
    have hb (x : M) := (Real.norm_eq_abs _).symm.trans_le (hf.bound x)
    rw [integrated_mean hn (hf.continuous one_pos) hb ht (hac.ae_le h),
      integrated_mean hp (hf.continuous one_pos) hb ht h]
    simp [Measure.real,hμ]
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · intro E he
    change IsClosed E at he
    let δ := fun n : ℕ => (1:ℝ)/(n+1)
    have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
    have hh (n : ℕ) : HolderControl (fun x => (thickenedIndicator (hd n) E x : ℝ)) 1
        (1 + ((δ n).toNNReal⁻¹ : ℝ≥0)) := by
      refine ⟨by positivity,fun x => ?_,fun x y => ?_⟩
      · rw [Real.norm_of_nonneg (by positivity)]
        exact (show (thickenedIndicator (hd n) E x : ℝ) ≤ 1 from
          by exact_mod_cast thickenedIndicator_le_one (hd n) E x).trans
          (le_add_of_nonneg_right (by positivity))
      rw [Real.rpow_one,← dist_eq_norm]
      exact ((lipschitzWith_thickenedIndicator (hd n) E).dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) dist_nonneg)
    have hν := tendsto_integral_thickenedIndicator_of_isClosed ν he hd
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hm := tendsto_integral_thickenedIndicator_of_isClosed μ he hd
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq := tendsto_nhds_unique hν ((hm.const_mul (ν.real univ)).congr
      (fun n => (hi _ _ (hh n)).symm))
    rw [smul_apply,smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rwa [ENNReal.toReal_mul]
  · simp [hμ]
  · rw [BorelSpace.measurable_eq (α := M),borel_eq_generateFrom_isClosed]

/-- Ergodicity of the real action.
The exceptional set in the invariance hypothesis may depend on time. -/
theorem ergodic_of_products [Measure.IsOpenPosMeasure μ]
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (hμ : μ univ = 1)
    (hw : ∀ p, Nonempty (ProductChart A μ p)) : Ergodic A μ := by
  intro S hs h
  have hn (t : ℝ) : MeasurePreserving (A.act t) (μ.restrict S) (μ.restrict S) := by
    let E : M ≃ᵐ M := {
      toFun := A.act t
      invFun := A.act (-t)
      left_inv x := by rw [A.add,neg_add_cancel,A.zero]
      right_inv x := by rw [A.add,add_neg_cancel,A.zero]
      measurable_toFun := (hp t).measurable
      measurable_invFun := (hp (-t)).measurable }
    have he : A.act t ⁻¹' S =ᵐ[μ] S := eventuallyEqSet_iff.mpr (h t)
    have he' : MeasurableEmbedding (A.act t) := E.measurableEmbedding
    have hh := (hp t).restrict_preimage_emb he' S
    rwa [Measure.restrict_congr_set he] at hh
  have hh := invariant_multiple hp hμ hw hn (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have he := congrArg (fun m : Measure M => m Sᶜ) hh
  simp only [Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
    Measure.restrict_apply₀ (hs.compl.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)),
    compl_inter_self,measure_empty] at he
  exact mul_eq_zero.mp he.symm

end Flows.Anosov.Visits
