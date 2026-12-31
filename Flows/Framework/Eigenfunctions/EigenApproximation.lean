module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! # Bounded Lipschitz approximation of the future coefficient -/

@[expose] public section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Flows.Framework
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- Lipschitz approximation of a closed indicator.
Multiply the thickened indicator by the complex value. The
error is supported in the outer layer of the thickening. -/
theorem eigen_thickening (s : Set X) (c : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (g : X → ℂ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ K) ∧
      ∀ x, ‖g x - s.indicator (fun _ => c) x‖ ≤
        ‖(thickening δ s \ s).indicator (fun _ => c) x‖ := by
  let u := thickenedIndicator hd s
  let g := fun x => (u x : ℝ) • c
  have hl : LipschitzWith (‖c‖₊ * δ.toNNReal⁻¹) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (lipschitzWith_thickenedIndicator hd s).dist_le_mul x y
    change dist (u x) (u y) ≤ _ at h
    rw [NNReal.dist_eq] at h
    unfold g
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,
      coe_nnNorm,mul_assoc,mul_comm _ ‖c‖]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hb (x) : ‖g x‖ ≤ ‖c‖ := by
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u x).coe_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast thickenedIndicator_le_one hd s x)
  refine ⟨g,max (‖c‖₊ * δ.toNNReal⁻¹) ‖c‖₊,hl.weaken (le_max_left _ _),
    fun x => (hb x).trans (by exact_mod_cast le_max_right (‖c‖₊ * δ.toNNReal⁻¹) ‖c‖₊),?_⟩
  intro x
  by_cases hx : x ∈ s
  · unfold g
    rw [show u x = 1 from thickenedIndicator_one hd s hx]
    simp [hx]
  rw [indicator_of_notMem hx,sub_zero]
  by_cases ht : x ∈ thickening δ s
  · rw [indicator_of_mem (show x ∈ thickening δ s \ s from ⟨ht,hx⟩)]
    exact hb x
  unfold g
  rw [show u x = 0 from thickenedIndicator_zero hd s ht]
  simp

variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- A thin outer layer.
The measure of the thickening decreases to that of the closed
set as the positive radius tends to zero. -/
theorem eigen_thin_layer {s : Set X} (hs : IsClosed s) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ν (thickening δ s \ s) < η := by
  have ht := tendsto_measure_thickening_of_isClosed (μ := ν)
    ⟨1,one_pos,measure_ne_top _ _⟩ hs
  have ha : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,h⟩ := (ha.and (ht.eventually
    (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _) hη.ne')))).exists
  exact ⟨δ,hd,measure_sdiff_lt_of_lt_add hs.nullMeasurableSet
    (self_subset_thickening hd s) (measure_ne_top _ _) h⟩

/-- Approximation of measurable indicators.
Approximate the set from within by a closed set. Use a thin
outer layer of the closed set to control the second error. -/
theorem eigen_lipschitz_indicator (c : ℂ) {t : Set X} (ht : MeasurableSet t)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X → ℂ, eLpNorm (g - t.indicator fun _ => c) 1 ν ≤ ε ∧
      ∃ K : ℝ≥0, LipschitzWith K g ∧ ∀ x, ‖g x‖ ≤ K := by
  obtain ⟨δ,hd,h⟩ := exists_Lp_half ℂ ν 1 hε
  obtain ⟨η,hη,ha⟩ := exists_eLpNorm_indicator_le (μ := ν) ENNReal.one_ne_top c hd.ne'
  have hp : 0 < (η : ℝ≥0∞) := ENNReal.coe_pos.mpr hη
  obtain ⟨s,hst,hs,hu⟩ := ht.exists_isClosed_sdiff_lt (measure_ne_top ν _) hp.ne'
  obtain ⟨r,hr,he⟩ := eigen_thin_layer (ν := ν) hs hp
  obtain ⟨g,K,hl,hb,hg⟩ := eigen_thickening s c hr
  have h₁ : eLpNorm (s.indicator (fun _ => c) - t.indicator (fun _ => c)) 1 ν ≤ δ := by
    rw [← eLpNorm_neg,neg_sub,← indicator_sdiff hst]
    exact ha _ hu.le (ht.diff hs.measurableSet).nullMeasurableSet
  have h₂ : eLpNorm (g - s.indicator (fun _ => c)) 1 ν ≤ δ := by
    refine le_trans ?_ (ha _ he.le (isOpen_thickening.measurableSet.diff hs.measurableSet).nullMeasurableSet)
    exact eLpNorm_mono (hl.continuous.measurable.aestronglyMeasurable.sub
      (measurable_const.indicator hs.measurableSet).aestronglyMeasurable) hg
  refine ⟨g,?_,K,hl,hb⟩
  simpa only [sub_add_sub_cancel] using (h _ _ h₂ h₁).le

/-- Lipschitz approximation in the integral norm.
A finite sum admits a common bound for its modulus and
Lipschitz constant. Apply density by simple functions. -/
theorem eigen_lipschitz_approx {W : X → ℂ} (hi : Integrable W ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ℂ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ K) ∧
      Integrable g ν ∧ (∫ x, ‖W x - g x‖ ∂ν) < ε := by
  let P := fun g : X → ℂ => ∃ K : ℝ≥0, LipschitzWith K g ∧ ∀ x, ‖g x‖ ≤ K
  have ha : ∀ f g, P f → P g → P (f+g) := by
    rintro f g ⟨K,hf,hk⟩ ⟨L,hg,hl⟩
    exact ⟨K+L,hf.add hg,fun x => (norm_add_le _ _).trans (add_le_add (hk x) (hl x))⟩
  obtain ⟨g,he,K,hl,hb⟩ := (memLp_one_iff_integrable.mpr hi).induction_dense
    ENNReal.one_ne_top P (fun c _ hs _ _ hd => eigen_lipschitz_indicator c hs hd)
    ha (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hg : Integrable g ν := (integrable_const (K : ℝ)).mono'
    hl.continuous.measurable.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨g,K,hl,hb,hg,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hg).aestronglyMeasurable] at he
  change (∫ x, ‖(W-g) x‖ ∂ν) ≤ ε / 2
  rw [integral_norm_eq_lintegral_eNorm (hi.sub hg).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)

end
end Flows.Framework
