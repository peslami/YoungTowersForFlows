import Flows.Billiards3D.Landing.FrontSigned

/-! # Normalized wave-front measures -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

/-- A test attaining total variation. -/
theorem sign_test {Y : Type*} [MeasurableSpace Y] (σ : SignedMeasure Y) :
    ∃ g : Y → ℝ, Measurable g ∧ (∀ y, |g y| ≤ 1) ∧
      signedTest σ g = σ.totalVariation.real univ := by
  classical
  obtain ⟨s,hs,hp,hn⟩ := σ.toJordanDecomposition.mutuallySingular
  let g := s.piecewise (fun _ => (-1:ℝ)) (fun _ => 1)
  refine ⟨g,Measurable.piecewise hs measurable_const measurable_const,?_,?_⟩
  · intro y
    by_cases hy : y ∈ s <;> simp [g,hy]
  have h₁ : g =ᵐ[σ.toJordanDecomposition.posPart] fun _ => 1 := by
    filter_upwards [ae_iff.mpr (show σ.toJordanDecomposition.posPart
      {y | ¬ y ∉ s} = 0 by simpa using hp)] with y hy
    exact piecewise_eq_of_notMem _ _ _ hy
  have h₂ : g =ᵐ[σ.toJordanDecomposition.negPart] fun _ => -1 := by
    filter_upwards [ae_iff.mpr (show σ.toJordanDecomposition.negPart
      {y | ¬ y ∈ s} = 0 from hn)] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  rw [signedTest,integral_congr_ae h₁,integral_congr_ae h₂]
  simp [SignedMeasure.totalVariation,Measure.real,ENNReal.toReal_add,measure_ne_top]

/-- Front measure with boundary normalization. -/
def RepresentsFront (h : T.FiniteHorizon) (ℓ : StdPair) (f : E3 × E3 → ℝ)
    (σ : SignedMeasure (Phase T)) :=
  ∀ g : Phase T → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
    (1+ℓ.bdry) * signedTest σ g = ∫ x, f x * g (project h x) ∂ℓ.meas

/-- Existence and uniform variation.
The extension away from the leaf need only agree on the leaf. -/
theorem Starts.normalized (h : T.FiniteHorizon) (hs : Starts T P ℓ)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ N) :
    ∃ σ : SignedMeasure (Phase T), RepresentsFront h ℓ f σ ∧ σ.totalVariation.real univ ≤ N := by
  obtain ⟨hm,ha,hb⟩ := hs.weight hf
  let _ : IsFiniteMeasure ℓ.meas := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable f ℓ.meas :=
    (integrable_const N).mono' ha (by simpa only [Real.norm_eq_abs] using hb)
  have hR := hs.pre.std.toIsGenStdPair.bdry_nonneg
  obtain ⟨σ,hσ⟩ := signed_image (hi.const_mul (1+ℓ.bdry)⁻¹) (project_meas h)
  have hr : RepresentsFront h ℓ f σ := by
    intro g hg h₁
    rw [hσ g hg h₁,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    field_simp
  refine ⟨σ,hr,?_⟩
  obtain ⟨g,hg,h₁,he⟩ := sign_test σ
  have ht : ∀ᵐ x ∂ℓ.meas, ‖f x * g (project h x)‖ ≤ N := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h₁ _)).trans hx
  have hu := norm_integral_le_of_norm_le_const ht
  rw [← hr g hg h₁,he,Real.norm_eq_abs,show ℓ.meas.real univ = 1 by simp [Measure.real,hm],mul_one] at hu
  exact (le_mul_of_one_le_left (show 0 ≤ σ.totalVariation.real univ by positivity) (le_add_of_nonneg_right hR)).trans
    ((le_abs_self _).trans hu)
end Flows.Billiards3D.Front
