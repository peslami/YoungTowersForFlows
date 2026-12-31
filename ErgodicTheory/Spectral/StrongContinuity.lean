module

public import ErgodicTheory.Spectral.OrbitCutoff

/-! # Strong continuity of a measurable flow -/

@[expose] public section
open MeasureTheory Filter Topology Set
namespace Flows.Framework.BorelFlow

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} [SFinite μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ψ : BorelFlow M) (h : ∀ t, MeasurePreserving (ψ.act t) μ μ)
  (f : Lp E 2 μ) (a : ℝ)

omit [SFinite μ] in
/-- Common time shift. Invariance removes the
auxiliary shift from the square integral of the increment. -/
theorem shifted_increment (t s : ℝ) :
    (∫ x, ‖f (ψ.act (s+t) x) - f (ψ.act (s+a) x)‖ ^ 2 ∂μ) =
      ‖Lp.compMeasurePreserving _ (h t) f - Lp.compMeasurePreserving _ (h a) f‖ ^ 2 := by
  let G := fun u => Lp.compMeasurePreserving _ (h u) f
  rw [← integral_sq]
  let k := fun x => ‖f (ψ.act t x) - f (ψ.act a x)‖ ^ 2
  have mk : StronglyMeasurable k :=
    (((Lp.stronglyMeasurable f).comp_measurable (ψ.time t)).sub
      ((Lp.stronglyMeasurable f).comp_measurable (ψ.time a))).norm.pow 2
  rw [add_comm s t, add_comm s a]
  simp_rw [ψ.add]
  change (∫ x, k (ψ.act s x) ∂μ) = _
  rw [← integral_map (h s).measurable.aemeasurable mk.aestronglyMeasurable, (h s).map_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (G t) (G a), Lp.coeFn_compMeasurePreserving f (h t),
    Lp.coeFn_compMeasurePreserving f (h a)] with x he ht ha
  change k x = ‖(G t - G a) x‖ ^ 2
  simp only [he, Pi.sub_apply, G, ht, ha, Function.comp_apply, k]

/-- Unit observation interval. For a translation
of size less than one, both times remain inside the cutoff.
The unit length gives the original squared norm. -/
theorem increment_le {t : ℝ} (ht : t ∈ Ioo (a-1) (a+1)) :
    ‖Lp.compMeasurePreserving _ (h t) f - Lp.compMeasurePreserving _ (h a) f‖ ^ 2 ≤
      ∫ x, ∫ s : ℝ, ‖ψ.cutoff f a (x,s+t) - ψ.cutoff f a (x,s+a)‖ ^ 2 ∂volume ∂μ := by
  have hi := difference_integrable (ψ.cutoff_mem h f a) a t
  rw [integral_integral_swap hi]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (0 : ℝ) 1)
    hi.integral_prod_right (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _))
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ x, ‖ψ.cutoff f a (x,s+t) - ψ.cutoff f a (x,s+a)‖ ^ 2 ∂μ) =
        ‖Lp.compMeasurePreserving _ (h t) f - Lp.compMeasurePreserving _ (h a) f‖ ^ 2 := by
    obtain ⟨hl,hu⟩ := hs
    obtain ⟨hl',hu'⟩ := ht
    have h₁ : s+t ∈ Icc (a-1) (a+2) := ⟨by linarith, by linarith⟩
    have h₂ : s+a ∈ Icc (a-1) (a+2) := ⟨by linarith, by linarith⟩
    simp only [cutoff, indicator_of_mem h₁, indicator_of_mem h₂]
    exact ψ.shifted_increment h f a t s
  rw [setIntegral_congr_fun measurableSet_Icc he, setIntegral_const]
  simp [Measure.real, Real.volume_Icc]

/-- Strong continuity. Apply translation continuity
on the product to the time restriction about each fixed time. -/
theorem strongly_continuous :
    Continuous (fun t => Lp.compMeasurePreserving _ (h t) f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := translated_family (ψ.cutoff_measurable f a) (ψ.cutoff_mem h f a) a
  have hs : Tendsto (fun t =>
      ‖Lp.compMeasurePreserving _ (h t) f - Lp.compMeasurePreserving _ (h a) f‖ ^ 2)
      (𝓝 a) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [Ioo_mem_nhds (sub_lt_self a zero_lt_one) (lt_add_one a)] with t hmem
    exact ψ.increment_le h f a hmem
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Flows.Framework.BorelFlow
