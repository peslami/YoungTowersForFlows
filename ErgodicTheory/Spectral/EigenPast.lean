module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Approximation using an initial segment of the past -/

@[expose] public section
open MeasureTheory Set MeasurableSpace
open scoped ENNReal symmDiff
namespace Flows.Framework
noncomputable section
variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]

/-- Sets determined by a finite past.
The future coordinate is unrestricted. Membership is unchanged
when the past is modified beyond a common initial segment. -/
def finitePastSets (X ι : Type*) [MeasurableSpace X] [MeasurableSpace ι] :
    Set (Set (X × (ℕ → ι))) :=
  {s | MeasurableSet s ∧ ∃ n : ℕ, ∀ x : X, ∀ y z : ℕ → ι,
    (∀ i < n, y i = z i) → ((x,y) ∈ s ↔ (x,z) ∈ s)}

/-- Ring of sets.
The larger of two lengths suffices for unions and differences. -/
theorem finitePastSets_ring : IsSetRing (finitePastSets X ι) where
  empty_mem := ⟨MeasurableSet.empty,0,fun _ _ _ _ => Iff.rfl⟩
  union_mem := by
    rintro s t ⟨hs,n,hn⟩ ⟨ht,m,hm⟩
    refine ⟨hs.union ht,max n m,fun x y z h => ?_⟩
    exact or_congr (hn x y z fun i hi => h i (hi.trans_le (le_max_left _ _)))
      (hm x y z fun i hi => h i (hi.trans_le (le_max_right _ _)))
  sdiff_mem := by
    rintro s t ⟨hs,n,hn⟩ ⟨ht,m,hm⟩
    refine ⟨hs.diff ht,max n m,fun x y z h => ?_⟩
    exact and_congr (hn x y z fun i hi => h i (hi.trans_le (le_max_left _ _)))
      (not_congr (hm x y z fun i hi => h i (hi.trans_le (le_max_right _ _))))

/-- Generation of the product measurable space.
The future projection and each separate past coordinate are
measurable for the generated structure. -/
theorem finitePastSets_generate :
    (inferInstance : MeasurableSpace (X × (ℕ → ι))) = generateFrom (finitePastSets X ι) := by
  refine le_antisymm ?_ (generateFrom_le fun s hs => hs.1)
  let m := generateFrom (finitePastSets X ι)
  have hf : @Measurable _ _ m _ (Prod.fst : X × (ℕ → ι) → X) := by
    intro s hs
    exact measurableSet_generateFrom ⟨measurable_fst hs,0,fun _ _ _ _ => Iff.rfl⟩
  have hg : @Measurable _ _ m _ (Prod.snd : X × (ℕ → ι) → ℕ → ι) := by
    apply measurable_pi_iff.mpr
    intro i s hs
    refine measurableSet_generateFrom ⟨((measurable_pi_apply i).comp measurable_snd) hs,
      i+1,fun x y z h => ?_⟩
    change y i ∈ s ↔ z i ∈ s
    rw [h i (Nat.lt_succ_self _)]
  exact fun s hs => (hf.prodMk hg) hs

variable {μ : Measure (X × (ℕ → ι))} [IsFiniteMeasure μ]

/-- Approximation of measurable sets.
The generating ring contains the whole space, so approximation
in the measure of the symmetric difference applies. -/
theorem finitePastSets_approx {s : Set (X × (ℕ → ι))} (hs : MeasurableSet s)
    {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ t ∈ finitePastSets X ι, μ (t ∆ s) < δ := by
  refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing finitePastSets_ring ?_
    finitePastSets_generate hs hd
  refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr ?_,by simp⟩
  exact ⟨MeasurableSet.univ,0,fun _ _ _ _ => Iff.rfl⟩

/-- Functions determined by a finite past.
Keep measurability and absolute integrability in the approximation
class, together with pointwise dependence on an initial segment. -/
def FinitePastFunction (μ : Measure (X × (ℕ → ι))) (g : X × (ℕ → ι) → ℂ) :=
  Measurable g ∧ Integrable g μ ∧ ∃ n : ℕ, ∀ x : X, ∀ y z : ℕ → ι,
    (∀ i < n, y i = z i) → g (x,y) = g (x,z)

/-- Approximation of constant multiples of indicators.
The error is the modulus of the coefficient times the measure
of the symmetric difference. -/
theorem finitePast_indicator (c : ℂ) {s : Set (X × (ℕ → ι))} (hs : MeasurableSet s)
    {δ : ℝ≥0∞} (hd : δ ≠ 0) :
    ∃ g : X × (ℕ → ι) → ℂ, eLpNorm (g - s.indicator fun _ => c) 1 μ ≤ δ ∧
      FinitePastFunction μ g := by
  obtain ⟨t,⟨ht,n,hn⟩,he⟩ := finitePastSets_approx (μ := μ) hs
    (ENNReal.div_pos hd (show ‖c‖ₑ ≠ ⊤ by finiteness))
  refine ⟨t.indicator (fun _ => c),?_,measurable_const.indicator ht,
    (integrable_const _).indicator ht,n,fun x y z h => ?_⟩
  · rw [eLpNorm_indicator_sub_indicator _ ht.nullMeasurableSet hs.nullMeasurableSet,
      eLpNorm_indicator_const (ht.symmDiff hs).nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one,div_one,ENNReal.rpow_one]
    exact (mul_le_mul_right he.le _).trans ENNReal.mul_div_le
  · by_cases h₁ : (x,y) ∈ t
    · rw [indicator_of_mem h₁,indicator_of_mem ((hn x y z h).mp h₁)]
    rw [indicator_of_notMem h₁,indicator_of_notMem (mt (hn x y z h).mpr h₁)]

/-- Approximation in the integral norm.
Use density by indicators and the closure of the approximation
class under addition. The length is common to every future. -/
theorem eigen_past_approx {Z : X × (ℕ → ι) → ℂ} (hi : Integrable Z μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (g : X × (ℕ → ι) → ℂ), Measurable g ∧ Integrable g μ ∧
      (∀ x : X, ∀ y z : ℕ → ι, (∀ i < n, y i = z i) → g (x,y) = g (x,z)) ∧
      (∫ p, ‖Z p - g p‖ ∂μ) < ε := by
  have ha : ∀ f g, FinitePastFunction μ f → FinitePastFunction μ g →
      FinitePastFunction μ (f+g) := by
    rintro f g ⟨hf,hi,n,hn⟩ ⟨hg,hj,m,hm⟩
    refine ⟨hf.add hg,hi.add hj,max n m,fun x y z h => ?_⟩
    exact congrArg₂ (· + ·) (hn x y z fun i hi => h i (hi.trans_le (le_max_left _ _)))
      (hm x y z fun i hi => h i (hi.trans_le (le_max_right _ _)))
  obtain ⟨g,he,hg,hj,n,hn⟩ := (memLp_one_iff_integrable.mpr hi).induction_dense
    ENNReal.one_ne_top (FinitePastFunction μ) (fun c _ hs _ _ hd => finitePast_indicator c hs hd)
    ha (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  refine ⟨n,g,hg,hj,hn,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hj).aestronglyMeasurable] at he
  change (∫ p, ‖(Z - g) p‖ ∂μ) ≤ ε / 2
  rw [integral_norm_eq_lintegral_eNorm (hi.sub hj).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)

end
end Flows.Framework
