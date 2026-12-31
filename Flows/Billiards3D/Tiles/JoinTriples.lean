import Flows.Billiards3D.Tiles.JoinInverseFibers

/-! # The initial endpoint and the scale are fixed -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {R : Set (X × X)}

/-- The measure on triples for one product.
Append the initial future and the constant scale to each second future. -/
def triples (μ : Measure X) (R : Set (X × X)) (x : X) : Measure (X × X × ℝ) :=
  (target μ R x).map (fun u => (x,u,1))

/-- Measurable dependence of the triple measure. -/
theorem triples_meas [IsFiniteMeasure μ] (hr : MeasurableSet R) :
    Measurable (triples μ R) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let f : X × X → X × X × ℝ := fun p => (p.1,p.2,1)
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have ht (x : X) : Measurable (fun u : X => (x,u,(1:ℝ))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have he : MeasurableSet (f ⁻¹' s ∩ R) := (hf hs).inter hr
  simp_rw [triples, Measure.map_apply (ht _) hs,target,smul_apply,smul_eq_mul,
    Measure.restrict_apply ((ht _) hs)]
  exact (measurable_measure_prodMk_left (ν:=μ) hr).inv.mul
    (measurable_measure_prodMk_left (ν:=μ) he)

/-- Total mass one for a positive fiber. -/
theorem triples_mass [IsFiniteMeasure μ] {x : X} (hx : 0 < μ (Prod.mk x ⁻¹' R)) :
    triples μ R x univ = 1 := by
  rw [triples,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  exact target_mass hx

/-- The selected triples have the prescribed coordinates. -/
theorem triples_mem [MeasurableSingletonClass X] (hr : MeasurableSet R) (x : X) :
    ∀ᵐ p ∂triples μ R x, p.1 = x ∧ (x,p.2.1) ∈ R ∧ p.2.2 = 1 := by
  have hf : Measurable (fun u : X => (x,u,(1:ℝ))) := by fun_prop
  refine (ae_map_iff hf.aemeasurable ?_).2 ?_
  · exact (measurable_fst (measurableSet_singleton x)).inter
      (((measurable_const.prodMk measurable_snd.fst) hr).inter
        (measurable_snd.snd (measurableSet_singleton (1:ℝ))))
  filter_upwards [target_mem (μ:=μ) hr x] with u hu
  exact ⟨rfl,hu,rfl⟩

end Flows.Billiards3D.Section
