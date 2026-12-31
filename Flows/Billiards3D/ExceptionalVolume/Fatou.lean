import Flows.Billiards3D.FluxCharts.Cutoffs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform bounds from finite sums of rescaled integrals -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {I : Finset ι} {Q : ι → Set X} {B : Set X} {ε M : ℝ}
variable {Y κ : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Bounded rescaled indicators vanishing eventually at almost every parameter
have integral tending to zero on a fixed finite parameter domain. -/
theorem rescaled_integral {F : ℕ → Y → ℝ} {C : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) ν)
    (hb : ∀ n, ∀ᵐ y ∂ν, ‖F n y‖ ≤ C)
    (hv : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, F n y = 0) :
    Tendsto (fun n => ∫ y, F n y ∂ν) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun _ => C) hm
      (integrable_const _) hb (hv.mono fun _ h => tendsto_const_nhds.congr' (h.mono fun _ ht => ht.symm))

omit [MeasurableSpace X] in
/-- Failure of uniformity would produce a sequence of scales and families.
The integral majorant is required only along such sequences. -/
theorem uniform_of_rescaling {A : ℝ → Finset ι → (ι → Set X) → Prop}
    {f : ℝ → Finset ι → (ι → Set X) → ℝ} {J : Finset κ}
    (hr : ∀ (h : ℕ → ℝ) (S : ℕ → Finset ι) (W : ℕ → ι → Set X),
      Tendsto h atTop (𝓝[>] (0:ℝ)) → (∀ n, 0 < h n) → (∀ n, A (h n) (S n) (W n)) →
      ∃ (F : κ → ℕ → Y → ℝ) (C : ℝ),
        (∀ᶠ n in atTop, f (h n) (S n) (W n) ≤ h n * ∑ j ∈ J, ∫ y, F j n y ∂ν) ∧
        ∀ j ∈ J, (∀ n, AEStronglyMeasurable (F j n) ν) ∧
          (∀ n, ∀ᵐ y ∂ν, ‖F j n y‖ ≤ C) ∧ (∀ᵐ y ∂ν, ∀ᶠ n in atTop, F j n y = 0)) :
    UniformSmall A f := by
  intro δ hδ
  by_contra h
  have hb : ∃ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∃ S W, A t S W ∧ δ*t < f t S W := by
    have hc := (not_eventually.mp h).and_eventually self_mem_nhdsWithin
    refine hc.mono fun t ht => ⟨ht.2,?_⟩
    have hn := ht.1
    push Not at hn
    exact hn
  obtain ⟨h,ht,hp⟩ := exists_seq_forall_of_frequently hb
  choose S W hw using fun n => (hp n).2
  obtain ⟨F,C,hu,hf⟩ := hr h S W ht (fun n => (hp n).1) (fun n => (hw n).1)
  have hl : Tendsto (fun n => ∑ j ∈ J, ∫ y, F j n y ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum J (fun j hj =>
      rescaled_integral (hf j hj).1 (hf j hj).2.1 (hf j hj).2.2)
  obtain ⟨n,hn,hd⟩ := (hu.and (hl.eventually (gt_mem_nhds hδ))).exists
  apply (hw n).2.not_ge
  refine hn.trans ?_
  rw [mul_comm δ]
  exact mul_le_mul_of_nonneg_left hd.le (hp n).1.le

end Flows.Billiards3D.Section.Polygon
end
