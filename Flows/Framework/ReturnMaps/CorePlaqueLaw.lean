module

public import Flows.Framework.ReturnMaps.CorePlaque

/-! # The two plaque changes of variables on unambiguous futures -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.PlaqueJacobian
noncomputable section
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
    {ν : ι → Measure X} {J H : ι → X → ℝ}
namespace Core
variable (U : Core B F A μ) (g : PlaqueJacobian B F A μ ν J H)
include g

/-- Restricted holonomy.
Test both measures on the original coordinate by the injective inclusion. -/
theorem holonomy (i : ι) :
    (ν i).comap (Subtype.val : U.carrier → X) =
      (μ.comap Subtype.val).withDensity (fun x => ENNReal.ofReal (Real.exp (H i x.val))) := by
  apply (MeasurableEmbedding.subtype_coe U.measurable).map_injective
  rw [(U.image_inclusion g i).map_eq,g.holonomy]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,withDensity_apply _ hs,
    withDensity_apply _ (measurable_subtype_coe hs)]
  exact ((U.inclusion.restrict_preimage hs).lintegral_comp (g.density i).exp.ennreal_ofReal).symm

/-- Restricted forward Jacobian.
Extend the test off the carrier and use the inclusion separately
on the departure strip and the image plaque. -/
theorem forward_integral (i : ι) (f : U.carrier → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in U.strip i, ENNReal.ofReal (Real.exp (J i z.val)) * f (U.shift z)
      ∂μ.comap Subtype.val) = ∫⁻ x, f x ∂(ν i).comap Subtype.val := by
  let u : U.carrier → X := Subtype.val
  let t := Function.extend u f (fun _ => 0)
  have ht : Measurable t :=
    (MeasurableEmbedding.subtype_coe U.measurable).measurable_extend hf measurable_const
  have he (x) : t (u x) = f x := Subtype.val_injective.extend_apply _ _ _
  have hw : Measurable (fun z => ENNReal.ofReal (Real.exp (J i z)) * t (F z)) :=
    (g.jacobian i).exp.ennreal_ofReal.mul (ht.comp g.future)
  calc
    _ = ∫⁻ z in U.strip i, ENNReal.ofReal (Real.exp (J i z.val)) * t (u (U.shift z))
        ∂μ.comap u := by simp only [he]; rfl
    _ = ∫⁻ z in A i, ENNReal.ofReal (Real.exp (J i z)) * t (F z) ∂μ :=
      (U.inclusion.restrict_preimage (g.sets i)).lintegral_comp hw
    _ = ∫⁻ x, t x ∂ν i := g.forward i t ht
    _ = ∫⁻ x, t (u x) ∂(ν i).comap u := ((U.image_inclusion g i).lintegral_comp ht).symm
    _ = _ := by simp only [he]; rfl

/-- Plaque laws on the unambiguous domain.
Both logarithms are restricted by inclusion, with no correction to either mass. -/
theorem law :
    PlaqueJacobian U.branches U.shift U.strip (μ.comap Subtype.val)
      (fun i => (ν i).comap Subtype.val) (fun i x => J i x.val) (fun i x => H i x.val) where
  mass := by
    simpa [g.mass] using U.inclusion.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  sets i := measurable_subtype_coe (g.sets i)
  cover := .of_forall fun x => by
    obtain ⟨i,hi,_⟩ := U.unique x.val x.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  disjoint i j hij := by
    have hd : Disjoint (U.strip i) (U.strip j) :=
      disjoint_left.mpr fun x hi hj => hij ((U.unique x.val x.property).unique hi hj)
    exact hd.aedisjoint
  inverse i := ((g.inverse i).comp measurable_subtype_coe).subtype_mk
  inside i x := g.inside i x.val
  right i x := Subtype.ext (g.right i x.val)
  left i x h := Subtype.ext (g.left i x.val h)
  future := (g.future.comp measurable_subtype_coe).subtype_mk
  jacobian i := (g.jacobian i).comp measurable_subtype_coe
  density i := (g.density i).comp measurable_subtype_coe
  forward := U.forward_integral g
  holonomy := U.holonomy g

end Core
end
end Flows.Framework.PlaqueJacobian
