module

public import Flows.Framework.Cancellation.EntryAverageIdentity

/-! # Comparison with a finite average of height translates -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
    {W : Ω → ℝ → ℝ} {K : ℝ} {N : ℕ}

/-- Integrated norm of a height difference.
For a fixed increment `t`, integrate the squared difference first over
the height line and then over the finite base measure `m`. -/
theorem shiftEnergy_product (hm : Measurable (uncurry W)) (hf : ∀ z, HeightBound (W z) K)
    (t : ℝ) :
    let D := fun p : Ω × ℝ => W p.1 p.2 - W p.1 (p.2 + t)
    Integrable (fun z => shiftEnergy (W z) t) m ∧ MemLp D 2 (m.prod volume) ∧
      lpNorm D 2 (m.prod volume) = Real.sqrt (∫ z, shiftEnergy (W z) t ∂m) := by
  intro D
  let U := fun z s => W z s - W z (s+t)
  have hu : Measurable (uncurry U) :=
    hm.sub (hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))
  have hb (z) : HeightBound (U z) (max (2*K) 0) :=
    ((hf z).energy (hm.comp (measurable_const.prodMk measurable_id)) t).mono (le_max_left _ _)
  have hi := (HeightBound.product (m := m) hu hb (le_max_right _ _)).1
  refine ⟨hi.integral_prod_left,(memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hi,?_⟩
  change lpNorm (uncurry U) 2 _ = _
  rw [← productHeight_lp hu,productHeight,integral_prod _ hi]
  rfl

/-- Cost of each term of the average.
After `e` steps with `e < N`, the integrated norm of the difference
is at most `N` times the norm for one step. -/
theorem shiftEnergy_step_bound (hm : Measurable (uncurry W)) (hf : ∀ z, HeightBound (W z) K)
    {e : ℕ} (he : e < N) (t : ℝ) :
    lpNorm (fun p : Ω × ℝ => W p.1 p.2 - W p.1 (p.2 + e*t)) 2 (m.prod volume) ≤
      (N : ℝ) * Real.sqrt (∫ z, shiftEnergy (W z) t ∂m) := by
  obtain ⟨hi,_,hu⟩ := shiftEnergy_product (m := m) hm hf (e*t)
  have hj := (shiftEnergy_product (m := m) hm hf t).1
  rw [hu,← Real.sqrt_sq (Nat.cast_nonneg N),← Real.sqrt_mul (sq_nonneg _),
    ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono hi (hj.const_mul _) fun z => ?_)
  exact (shiftEnergy_nat_mul (hf z) (hm.comp (measurable_const.prodMk measurable_id)) e t).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg e) (Nat.cast_le.mpr he.le) 2) (shiftEnergy_nonneg _ _))

omit [MeasurableSpace Ω] in
/-- Difference from the average.
Subtracting the average from the original profile gives the
average of the successive differences from the initial height. -/
theorem heightStepAverage_sub (W : Ω → ℝ → ℝ) (hN : 0 < N) (t : ℝ) :
    uncurry W - uncurry (heightStepAverage W N t) =
      (N : ℝ)⁻¹ • ∑ e ∈ Finset.range N, fun p : Ω × ℝ => W p.1 p.2 - W p.1 (p.2 + e*t) := by
  funext p
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  simp only [Pi.sub_apply,uncurry,heightStepAverage,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [mul_sub,inv_mul_cancel_left₀ hp.ne']

/-- Norm of the difference from the average.
The triangle inequality for the finite sum retains the uniform
bound for its terms after division by the number of terms `N`. -/
theorem heightStepAverage_gap (hm : Measurable (uncurry W)) (hf : ∀ z, HeightBound (W z) K)
    (hN : 0 < N) (t : ℝ) :
    let D := uncurry W - uncurry (heightStepAverage W N t)
    MemLp D 2 (m.prod volume) ∧ lpNorm D 2 (m.prod volume) ≤
      (N : ℝ) * Real.sqrt (∫ z, shiftEnergy (W z) t ∂m) := by
  dsimp only
  rw [heightStepAverage_sub W hN t]
  let F := fun e : ℕ => fun p : Ω × ℝ => W p.1 p.2 - W p.1 (p.2 + e*t)
  have hi : ∀ e ∈ Finset.range N, MemLp (F e) 2 (m.prod volume) :=
    fun e _ => (shiftEnergy_product hm hf (e*t)).2.1
  refine ⟨(memLp_finsetSum' _ hi).const_smul _,?_⟩
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (by positivity)]
  refine (inv_mul_le_iff₀ hp).mpr ((lpNorm_sum_le hi (by norm_num)).trans ?_)
  have hu := Finset.sum_le_sum (s := Finset.range N) fun e he =>
    shiftEnergy_step_bound (m := m) hm hf (Finset.mem_range.mp he) t
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hu

/-- Restricted norm of the original profile.
Use the full norm for the finite average, and pay for its difference
from the original profile only over the set `S`. -/
theorem heightStepAverage_bound (hm : Measurable (uncurry W)) (hf : ∀ z, HeightBound (W z) K)
    (hN : 0 < N) (S : Set Ω) (t : ℝ) :
    let A := heightStepAverage W N t
    Integrable (fun p => uncurry A p ^ 2) (m.prod volume) ∧
    Integrable (fun z => shiftEnergy (W z) t) (m.restrict S) ∧
    productHeight (m.restrict S) W ≤ productHeight m A +
      (N : ℝ) * Real.sqrt (∫ z in S, shiftEnergy (W z) t ∂m) := by
  intro A
  have hi := (HeightBound.product (m := m) hm
    (fun z => (hf z).mono (le_max_left K 0)) (le_max_right _ _)).1
  have hw := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have ha : MemLp (uncurry A) 2 (m.prod volume) := by
    simpa only [sub_sub_cancel] using hw.sub (heightStepAverage_gap (m := m) hm hf hN t).1
  have hμ := Measure.prod_mono (Measure.restrict_le_self (μ := m) (s := S))
    (le_refl (volume : Measure ℝ))
  refine ⟨ha.integrable_sq,(shiftEnergy_product hm hf t).1,?_⟩
  rw [productHeight_lp hm]
  refine (lpNorm_le_lpNorm_add_lpNorm_sub' (ha.mono_measure hμ) (by norm_num)).trans
    (add_le_add ?_ (heightStepAverage_gap (m := m.restrict S) hm hf hN t).2)
  have hu : Measurable (uncurry A) := by
    unfold A heightStepAverage uncurry
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_)
    exact hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  rw [← productHeight_lp hu,productHeight,productHeight]
  exact Real.sqrt_le_sqrt (integral_mono_measure hμ
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) ha.integrable_sq)

end
end Flows.Framework
