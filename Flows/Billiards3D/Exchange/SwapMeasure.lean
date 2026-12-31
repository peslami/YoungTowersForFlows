import Flows.Billiards3D.Endpoints.EndNull

/-! # The permutation of four endpoint positions -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exchange the second endpoints.
Both starting positions stay fixed. -/
def permute (p : (X × Y) × (X × Y)) := ((p.1.1,p.2.2),(p.2.1,p.1.2))

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Permute twice. -/
theorem permute_twice : Function.Involutive (permute (X := X) (Y := Y)) := fun _ => rfl

/-- Exchange of four possibly different measures. -/
theorem permute_product (α γ : Measure X) (β δ : Measure Y)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving permute ((α.prod β).prod (γ.prod δ)) ((α.prod δ).prod (γ.prod β)) := by
  have h₁ := measurePreserving_prodAssoc α β (γ.prod δ)
  have h₂ := Measure.measurePreserving_swap (μ := β) (ν := γ.prod δ)
  have h₃ := (Measure.measurePreserving_swap (μ := γ) (ν := δ)).prod (MeasurePreserving.id β)
  have h₄ := measurePreserving_prodAssoc δ γ β
  have h₅ := (measurePreserving_prodAssoc α δ (γ.prod β)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id α).prod (h₄.comp (h₃.comp h₂))).comp h₁)

variable {μ ν : Measure X} {ρ σ : Measure Y} {W V : Y → X} {D E : Y → ℝ≥0∞} {A : Set (X × X)}

/-- Transport pair. -/
theorem transport_pair [SFinite ρ] [SFinite σ] (hW : Measurable W) (hV : Measurable V)
    (hD : Measurable D) (hE : Measurable E)
    (h₁ : μ = (ρ.withDensity D).map W) (h₂ : ν = (σ.withDensity E).map V)
    (ha : MeasurableSet A) :
    (μ.prod ν) A = ∫⁻ y, A.indicator (fun _ => D y.1 * E y.2) (W y.1,V y.2) ∂ρ.prod σ := by
  rw [h₁,h₂,Measure.map_prod_map _ _ hW hV,prod_withDensity hD hE,
    Measure.map_apply (hW.prodMap hV) ha,withDensity_apply _ ((hW.prodMap hV) ha),
    ← lintegral_indicator ((hW.prodMap hV) ha)]
  exact lintegral_congr fun y => by rfl

/-- Transport value. -/
theorem transport_value {μ : Measure X} {ρ : Measure Y}
    (hW : Measurable W) (hD : Measurable D)
    (h : ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = ∫⁻ y, D y * f (W y) ∂ρ) :
    μ = (ρ.withDensity D).map W := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  erw [h f hf,lintegral_map hf hW,lintegral_withDensity_eq_lintegral_mul _ hD (hf.comp hW)]
  rfl

/-- Integrate a one-sided comparison after transport.
It suffices to compare densities at almost every source and image position. -/
theorem transport_bound {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z}
    {f g : Z → ℝ≥0∞} {U : Z → Z} {K : ℝ≥0∞}
    (h : MeasurePreserving U μ ν) (hg : Measurable g)
    (he : ∀ᵐ z ∂μ, f z ≤ K * g (U z)) :
    (∫⁻ z, f z ∂μ) ≤ K * ∫⁻ z, g z ∂ν := by
  erw [← h.lintegral_comp hg,← lintegral_const_mul _ (hg.comp h.measurable)]
  exact lintegral_mono_ae he

variable {T : Table} {z v : Word T} {n : ℕ}

/-- Exchange the two future words.
Only indices strictly after zero change. -/
def switched (z v : Word T) : Word T := fun i => if i ≤ 0 then z i else v i

/-- Switched twice. -/
theorem switched_twice (z v : Word T) : switched (switched z v) (switched v z) = z := by
  funext i
  by_cases h : i ≤ 0 <;> simp [switched,h]

instance (a : Label T) : IsFiniteMeasure (obstacleArea a) := by
  unfold obstacleArea
  infer_instance

instance (z : Word T) (n : ℕ) : IsFiniteMeasure (endArea z n) := by
  unfold endArea
  infer_instance

/-- Permute area. -/
theorem permute_area (z v : Word T) (hn : 0 < n) :
    MeasurePreserving permute ((endArea z n).prod (endArea v n))
      ((endArea (switched z v) n).prod (endArea (switched v z) n)) := by
  simp only [endArea,switched,show -(n:ℤ) ≤ 0 by omega,show ¬ (n:ℤ) ≤ 0 by omega,
    ite_true,ite_false]
  exact permute_product _ _ _ _

end Flows.Billiards3D.Section.Polygon
