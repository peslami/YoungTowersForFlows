module

public import Flows.Framework.Displacement.DisplacementBoxes
public import Flows.Framework.Recovery.HeightMean

/-! # Averaging on disjoint sections of stable plaques

Fix the future and the height from the stable origin. All integrals
in this file use the same finite measure on the past coordinate.
-/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework.Boxes

variable {Y ι : Type*} [MeasurableSpace Y] {m : Measure Y} [IsFiniteMeasure m]
    {A : Set Y} {f g : Y → ℝ}

/-- Integral of a section mean. Integrating the
normalized mean restores the original integral even on a null section. -/
theorem mean_mass (m : Measure Y) [IsFiniteMeasure m] (A : Set Y) (f : Y → ℝ) :
    (∫ _ in A, (∫ y, f y ∂pastMeasure m A) ∂m) = ∫ y in A, f y ∂m := by
  by_cases h : m A = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  rw [setIntegral_const, smul_eq_mul, pastMeasure, integral_smul_measure,
    smul_eq_mul, Measure.real, ENNReal.toReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top m A⟩), one_mul]

/-- Square bound on one section. Apply the square
bound for a normalized measure before restoring the section mass. -/
theorem section_square (ha : MeasurableSet A)
    (hg : EqOn g (fun _ => ∫ y, f y ∂pastMeasure m A) A)
    (hi : Integrable (fun y => f y ^ 2) m) :
    IntegrableOn (fun y => g y ^ 2) A m ∧
    (∫ y in A, g y ^ 2 ∂m) ≤ ∫ y in A, f y ^ 2 ∂m := by
  have he : EqOn (fun y => g y ^ 2) (fun _ => (∫ y, f y ∂pastMeasure m A)^2) A :=
    fun y hy => congrArg (· ^ 2) (hg hy)
  refine ⟨(integrable_const _).integrableOn.congr_fun he.symm ha, ?_⟩
  by_cases h : m A = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  rw [setIntegral_congr_fun ha he, ← mean_mass m A (fun y => f y ^ 2),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (height_mean_square (past_mass (pos_of_ne_zero h)) f
    (hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr h))) ENNReal.toReal_nonneg

variable [Countable ι] {S : ι → Set Y}

/-- Partial mean on a plaque. The mean is taken
separately on each section. The uncovered pasts retain their values. -/
structure SectionMean (m : Measure Y) (S : ι → Set Y) (f g : Y → ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (S i)
  disjoint : Pairwise (onFun Disjoint S)
  inside : ∀ i, EqOn g (fun _ => ∫ y, f y ∂pastMeasure m (S i)) (S i)
  outside : EqOn g f (⋃ i, S i)ᶜ

namespace SectionMean

/-- Square bound on the plaque. Summing the section
bounds gives integrability even for countably many sections. -/
theorem square (h : SectionMean m S f g) (hi : Integrable (fun y => f y ^ 2) m) :
    Integrable (fun y => g y ^ 2) m ∧
    (∫ y, g y ^ 2 ∂m) ≤ ∫ y, f y ^ 2 ∂m := by
  have ha := MeasurableSet.iUnion h.measurable
  have he : EqOn (fun y => g y ^ 2) (fun y => f y ^ 2) (⋃ i, S i)ᶜ :=
    fun y hy => congrArg (· ^ 2) (h.outside hy)
  have hb := fun i => section_square (h.measurable i) (h.inside i) hi
  have hf := hasSum_integral_iUnion h.measurable h.disjoint hi.integrableOn
  have hs : Summable (fun i => ∫ y in S i, g y ^ 2 ∂m) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun i => (hb i).2) hf.summable
  have hu : IntegrableOn (fun y => g y ^ 2) (⋃ i, S i) m := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun i => (hb i).1) ?_
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hs
  have hg : Integrable (fun y => g y ^ 2) m := integrableOn_univ.mp (by
    simpa only [union_compl_self] using hu.union (hi.integrableOn.congr_fun he.symm ha.compl))
  refine ⟨hg, ?_⟩
  rw [← integral_add_compl ha hg, ← integral_add_compl ha hi,
    setIntegral_congr_fun ha.compl he, integral_iUnion h.measurable h.disjoint hu,
    ← hf.tsum_eq]
  exact add_le_add (hs.tsum_le_tsum (fun i => (hb i).2) hf.summable) le_rfl

/-- Testing the residual. A multiplier constant
on each section gives zero integral against the residual. -/
theorem test (h : SectionMean m S f g) (hf : Integrable f m) (hg : Integrable g m)
    {w : Y → ℝ} (hw : ∀ i, ∃ c, EqOn w (fun _ => c) (S i))
    (hi : Integrable (fun y => w y * (f y - g y)) m) :
    (∫ y, w y * (f y - g y) ∂m) = 0 := by
  have ha := MeasurableSet.iUnion h.measurable
  have hz : EqOn (fun y => w y * (f y - g y)) (fun _ => 0) (⋃ i, S i)ᶜ := by
    intro y hy
    simp [h.outside hy]
  rw [← integral_add_compl ha hi, setIntegral_congr_fun ha.compl hz,
    integral_zero, add_zero, integral_iUnion h.measurable h.disjoint hi.integrableOn]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  intro i
  obtain ⟨c, hc⟩ := hw i
  have he : EqOn (fun y => w y * (f y - g y)) (fun y => c * (f y - g y)) (S i) :=
    fun y hy => congrArg (· * (f y - g y)) (hc hy)
  rw [setIntegral_congr_fun (h.measurable i) he, integral_const_mul,
    integral_sub hf.restrict hg.restrict, setIntegral_congr_fun (h.measurable i) (h.inside i),
    mean_mass, sub_self, mul_zero]

/-- Preservation of the integral. The constant
multiplier tests the difference of the two integrals. -/
theorem integral_eq (h : SectionMean m S f g) (hf : Integrable f m) (hg : Integrable g m) :
    (∫ y, g y ∂m) = ∫ y, f y ∂m := by
  have ht := h.test hf hg (w := fun _ => 1) (fun _ => ⟨1, fun _ _ => rfl⟩)
    (by simp only [one_mul]; exact hf.sub hg)
  simp only [one_mul, integral_sub hf hg, sub_eq_zero] at ht
  exact ht.symm

/-- Orthogonality on a plaque. The partial mean
itself is an admissible multiplier for square integrable data. -/
theorem orthogonal (h : SectionMean m S f g) (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    Integrable (fun y => g y * (f y - g y)) m ∧ (∫ y, g y * (f y - g y) ∂m) = 0 := by
  have hi := hg.integrable_mul (hf.sub hg)
  exact ⟨hi, h.test (hf.integrable (by norm_num)) (hg.integrable (by norm_num))
    (fun i => ⟨_, h.inside i⟩) hi⟩

end SectionMean

end Flows.Framework.Boxes
