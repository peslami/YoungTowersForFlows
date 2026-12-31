module

public import Flows.Anosov.Conformal.AppendixPoint

/-! # Conformality beyond the open arc -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D E : LeafDistance A ℝ a} {L δ τ J : ℝ} {V : ℝ → Set ℝ} {d' : M → M → ℝ}
    {C : Set (LeafDistance A ℝ a)} {c B : ℝ≥0∞}

/-- Adding the endpoints. Prove the density formula on the
open part and discard the countable set of remaining points in both leaves.
No continuity at an endpoint is required. -/
theorem MassBounds.conformal {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hD : D ∈ C) (hE : E ∈ C)
    {W V Z : Set ℝ} {f g s u : ℝ → ℝ} (hv : MeasurableSet V)
    (hf : MapsTo f W V) (hi : InvOn g f W V) (hg : ContinuousOn g V)
    (hu : ∀ p ∈ W, u (f p) = -s p)
    (h₁ : ∀ p ∈ W, D.TransportAt E r f s W p) (h₂ : ∀ q ∈ V, E.TransportAt D r g u V q)
    (hz : MeasurableSet Z) (hw : (Z \ W).Countable) :
    E.leafMeasure ha φ P r (f '' Z) =
      ∫⁻ p in Z, ENNReal.ofReal (exp (D.density E φ P f s p)) ∂D.leafMeasure ha φ P r := by
  let := h.null_singletons hφ hα hr hc hτ hD
  let := h.null_singletons hφ hα hr hc hτ hE
  have hs : Z \ (Z \ W) ⊆ W := by intro x hx; exact by_contra fun hh => hx.2 ⟨hx.1,hh⟩
  have he := LeafDistance.conformal hφ hα ha hr P hv hf hi hg hu h₁ h₂
    (hz.diff hw.measurableSet) hs
  have he' : Z \ (Z \ W) =ᵐ[D.leafMeasure ha φ P r] Z :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hw.measure_zero _))
  rw [Measure.restrict_congr_set he'] at he
  rw [← he]
  apply le_antisymm _ (measure_mono (image_mono sdiff_subset))
  have hh : f '' Z ⊆ f '' (Z \ (Z \ W)) ∪ f '' (Z \ W) := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases hq : p ∈ Z \ W
    · exact Or.inr (mem_image_of_mem _ hq)
    exact Or.inl (mem_image_of_mem _ ⟨hp,hq⟩)
  refine (measure_mono hh).trans ((measure_union_le _ _).trans_eq ?_)
  rw [(hw.image f).measure_zero,add_zero]

end LeafDistance
end Flows.Anosov.Flow
