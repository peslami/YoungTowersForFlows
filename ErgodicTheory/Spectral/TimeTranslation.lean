module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Time translations in the square integral -/

@[expose] public section
open MeasureTheory Filter Topology Set
namespace Flows.Framework.BorelFlow

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Square integral. Use the real inner product
also for complex observables. -/
theorem integral_sq (f : Lp E 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Translations on the time line. The square
integral of the increment tends to zero at each fixed time. -/
theorem translated_sq {g : ℝ → E} (hg : MemLp g 2 volume) (a : ℝ) :
    Tendsto (fun t => ∫ s : ℝ, ‖g (s+t) - g (s+a)‖ ^ 2) (𝓝 a) (𝓝 0) := by
  let A : ℝ → C(ℝ, ℝ) := fun t => ⟨fun s => s+t, continuous_id.add continuous_const⟩
  have hA : Continuous A := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  have h (t : ℝ) : MeasurePreserving (A t) volume volume :=
    measurePreserving_add_right volume t
  let G := fun t => Lp.compMeasurePreserving (A t) (h t) (hg.toLp g)
  have hG : Continuous G := continuous_const.compMeasurePreservingLp hA h (by simp)
  have ht := (((hG.sub (continuous_const (y := G a))).norm).pow 2).tendsto a
  change Tendsto (fun t => ‖G t - G a‖ ^ 2) (𝓝 a) (𝓝 (‖G a - G a‖ ^ 2)) at ht
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr' (.of_forall fun t => ?_)
  rw [← integral_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (G t) (G a), Lp.coeFn_compMeasurePreserving (hg.toLp g) (h t),
    Lp.coeFn_compMeasurePreserving (hg.toLp g) (h a),
    (h t).quasiMeasurePreserving.ae hg.coeFn_toLp,
    (h a).quasiMeasurePreserving.ae hg.coeFn_toLp] with s hs ht' ha he hd
  simp only [hs, Pi.sub_apply, G, ht', ha, Function.comp_apply, he, hd]
  rfl


variable [SFinite μ] {g : M × ℝ → E}

omit [InnerProductSpace ℝ E] in
/-- Integrability of translated differences.
Translate only the second factor of the product measure. -/
theorem difference_integrable (hg : MemLp g 2 (μ.prod volume)) (a t : ℝ) :
    Integrable (fun p : M × ℝ => ‖g (p.1,p.2+t) - g (p.1,p.2+a)‖ ^ 2)
      (μ.prod volume) := by
  have h (u : ℝ) := hg.comp_measurePreserving
    ((MeasurePreserving.id μ).prod (measurePreserving_add_right volume u))
  exact (memLp_two_iff_integrable_sq_norm ((h t).sub (h a)).aestronglyMeasurable).mp ((h t).sub (h a))

/-- Time translation with a parameter.
Four times the square integral on each time line dominates
the integral of the squared increment. -/
theorem translated_family (hm : StronglyMeasurable g) (hg : MemLp g 2 (μ.prod volume))
    (a : ℝ) : Tendsto (fun t => ∫ x, ∫ s : ℝ, ‖g (x,s+t) - g (x,s+a)‖ ^ 2 ∂volume ∂μ)
      (𝓝 a) (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have H (t : ℝ) := difference_integrable hg a t
  rw [← integral_zero M ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * ∫ s : ℝ, ‖g (x,s)‖ ^ 2)
    (.of_forall fun t => (H t).integral_prod_left.1) ?_
    (hi.integral_prod_left.const_mul 4) ?_
  · refine .of_forall fun t => ?_
    filter_upwards [hi.prod_right_ae, (H t).prod_right_ae] with x hx hd
    let k := fun s : ℝ => ‖g (x,s)‖ ^ 2
    have hk (u : ℝ) : Integrable (fun s => k (s+u)) volume :=
      (measurePreserving_add_right volume u).integrable_comp_of_integrable hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫ s, 2 * k (s+t) + 2 * k (s+a) := by
        apply integral_mono hd (((hk t).const_mul 2).add ((hk a).const_mul 2))
        intro s
        dsimp [k]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
          (by nlinarith [sq_nonneg (‖g (x,s+t)‖ - ‖g (x,s+a)‖)])
      _ = _ := by
        rw [integral_add ((hk t).const_mul 2) ((hk a).const_mul 2), integral_const_mul,
          integral_const_mul, integral_add_right_eq_self k, integral_add_right_eq_self k]
        unfold k
        ring
  · filter_upwards [hi.prod_right_ae] with x hx
    exact translated_sq (g := fun s => g (x,s))
      ((memLp_two_iff_integrable_sq_norm
        (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx) a

end Flows.Framework.BorelFlow
