module

public import Flows.Framework.Profiles.EntryWindows

/-! # Pairing a supported height profile with a stable difference -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Square of a height pairing.
Restrict the second function to the support interval of the
first before applying the integral Cauchy–Schwarz inequality. -/
theorem height_window_pair {h : ℝ → ℝ} {b : ℝ} (hm : Measurable f) (hf : HeightBound f K)
    (hs : ∀ s, s ∉ Ico a b → f s = 0)
    (hh : Measurable h) (hi : IntegrableOn (fun s => h s ^ 2) (Ico a b)) :
    (∫ s, f s * h s)^2 ≤ K^2 * ∫ s in Ico a b, h s ^ 2 := by
  let w := (Ico a b).indicator h
  have he : (fun s => w s ^ 2) = (Ico a b).indicator (fun s => h s ^ 2) := by
    funext s
    by_cases hx : s ∈ Ico a b <;> simp [w,hx]
  have hw : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq (hh.indicator measurableSet_Ico).aestronglyMeasurable).mpr
    rw [he]
    exact hi.integrable_indicator measurableSet_Ico
  have hj := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hf.2.1
  have hu : (fun s => f s * h s) = (fun s => f s * w s) := by
    funext s
    by_cases hx : s ∈ Ico a b
    · rw [show w s = h s from indicator_of_mem hx _]
    simp [hs s hx]
  rw [hu,← sq_abs]
  have ht := (abs_integral_le_integral_abs (f := fun s => f s * w s) (μ := volume)).trans
    ((height_product_le hj hw).trans (mul_le_mul_of_nonneg_right hf.size
      (show 0 ≤ heightSize w from Real.sqrt_nonneg _)))
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow,heightSize,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),he,
    integral_indicator measurableSet_Ico]

/-- Height pairing at a fixed base point.
Only height is integrated. The past and future stay fixed. -/
def pastPair (u : Profile X Y) (t : ℝ) (g : M → ℝ) (p : X × (ℕ → ι)) :=
  ∫ s, u.value p.1 s * V.testDifference g u.past t p s

/-- Measurable pairing.
Integrate the difference of the two stable observation integrands. -/
theorem past_pair_formula (u : Profile X Y) (t : ℝ) (hg : UnitLip g) :
    Integrable (V.pastPair u t g) V.E.m ∧
    V.pastError u t g = ∫ p, V.pastPair u t g p ∂V.E.m := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hm := (hg.control.continuous zero_lt_one).measurable
  have hb (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  have hi := V.stable_pair_integrable (profile_integrable T.mass u)
    (V.measurable.comp measurable_snd) t hm hb
  have hj := V.stable_pair_integrable (profile_integrable T.mass u)
    (measurable_const (a := u.past)) t hm hb
  have he : Integrable (fun z : (X × (ℕ → ι)) × ℝ =>
      u.value z.1.1 z.2 * V.testDifference g u.past t z.1 z.2) (V.E.m.prod volume) := by
    simp only [testDifference,mul_sub]
    exact hj.sub hi
  rw [V.past_error_eq u t hm hb]
  exact ⟨he.integral_prod_left,integral_prod _ he⟩

/-- Squared error of a supported profile.
Apply the normalized square estimate on the joint measure.
The window needs to contain the support only. -/
theorem past_square (hg : UnitLip g) (t : ℝ) (n : ℕ)
    (hs : ∀ x s, s ∉ Ico a (a+n) → u.value x s = 0)
    (hk : ∀ x, HeightBound (u.value x) K)
    (hi : Integrable (V.windowError g u.past t a n) V.E.m) :
    (V.pastError u t g)^2 ≤ K^2 * ∫ p, V.windowError g u.past t a n p ∂V.E.m := by
  have he (p : X × (ℕ → ι)) : (V.pastPair u t g p)^2 ≤
      K^2 * V.windowError g u.past t a n p := by
    obtain ⟨hm,hb⟩ := V.test_square hg u.past t p a (a+n)
    exact height_window_pair (u.slice p.1) (hk p.1) (hs p.1) hm hb
  obtain ⟨hj,hf⟩ := V.past_pair_formula u t hg
  have hw : Integrable (fun p => (V.pastPair u t g p)^2) V.E.m := by
    refine (hi.const_mul (K^2)).mono' ((hj.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he p
  have hm : V.E.m univ = 1 := by rw [← Measure.snd_univ,V.E.mass]
  rw [hf,← integral_const_mul]
  exact (height_mean_square hm _ hw).trans (integral_mono hw (hi.const_mul _) he)

end
end Flows.Framework.YoungStructure.Realization
