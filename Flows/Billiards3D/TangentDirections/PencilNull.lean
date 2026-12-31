import Flows.Billiards3D.TangentDirections.PencilFrame
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Nullity of regular zero sets without choosing coordinate charts -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open MeasureTheory Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Intersect with every translate of a fixed line. The zeros with
nonzero directional derivative are isolated even for merely measurable f. -/
theorem directional_null (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℝ)
    (hf : Measurable f) (v : V) : ∀ᵐ x ∂μ, f x = 0 → fderiv ℝ f x v = 0 := by
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  let S := {x | f x = 0 ∧ fderiv ℝ f x v ≠ 0}
  have hm : MeasurableSet S := (measurableSet_eq_fun hf measurable_const).inter
    (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ f v) measurable_const).compl
  suffices h : ∀ᵐ x ∂μ, x ∈ Sᶜ from h.mono fun x hx h0 => by
    by_contra hne
    exact hx ⟨h0,hne⟩
  apply ae_mem_of_ae_add_linearMap_mem L volume μ hm.compl
  intro y
  let g (t : ℝ) := y + t • v
  let U := g ⁻¹' S
  have hu : IsDiscrete U := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    have hn : fderiv ℝ f (g t) v ≠ 0 := ht.2
    have hd : DifferentiableAt ℝ f (g t) := by
      by_contra h
      rw [fderiv_zero_of_not_differentiableAt h] at hn
      exact hn rfl
    have hg : HasDerivAt g v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    have he := (hd.hasFDerivAt.comp_hasDerivAt t hg).eventually_ne (c := 0) hn
    obtain ⟨W,hw,hw',ht'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    refine ⟨W,hw',Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ht',ht⟩)⟩
    rintro s ⟨hs,hs'⟩
    by_contra hst
    exact hw hs hst hs'.1
  exact ((HereditarilyLindelofSpace.isLindelof U).countable_of_isDiscrete hu).ae_notMem volume

theorem regular_null (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℝ)
    (hf : Measurable f) : ∀ᵐ x ∂μ, f x = 0 → fderiv ℝ f x = 0 := by
  let b := Module.finBasis ℝ V
  filter_upwards [ae_all_iff.mpr fun i => directional_null μ f hf (b i)] with x hx h0
  exact ContinuousLinearMap.coe_injective (b.ext fun i => hx i h0)

end Flows.Billiards3D.Section.Polygon.Pencil
end
