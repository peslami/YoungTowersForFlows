module

public import Flows.Anosov.Records.RecordsImages

/-! # Evaluating the ordered images -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {ι : J → Type} (D : ∀ j, Stopping ν (ι j)) (M a : J → ℝ) {E : Set X}

/-- Both coordinate projections.
Use the lower bound one for each multiplier. -/
theorem mixture_all (he : MeasurableSet E) (hm : ∀ j, 1 ≤ M j) :
    mixture D M a (E ×ˢ univ ×ˢ univ) = mixture D M a (E ×ˢ univ ×ˢ Ici 1) ∧
    mixture D M a (univ ×ˢ E ×ˢ univ) = mixture D M a (E ×ˢ univ ×ˢ Ici 1) := by
  have ha : mixture D M a (E ×ˢ univ ×ˢ univ) = mixture D M a (E ×ˢ univ ×ˢ Ici 1) := by
    rw [mixture,Measure.sum_apply _ (he.prod (MeasurableSet.univ.prod MeasurableSet.univ)),
      Measure.sum_apply _ (he.prod (MeasurableSet.univ.prod measurableSet_Ici))]
    refine tsum_congr fun j => ?_
    have h := hm j
    simp only [smul_apply,(D j).read (M j) he MeasurableSet.univ MeasurableSet.univ,
      (D j).read (M j) he MeasurableSet.univ measurableSet_Ici,mem_univ,mem_Ici,h,ite_true]
  refine ⟨ha,Eq.trans ?_ ha⟩
  rw [mixture,Measure.sum_apply _ (MeasurableSet.univ.prod (he.prod MeasurableSet.univ)),
    Measure.sum_apply _ (he.prod (MeasurableSet.univ.prod MeasurableSet.univ))]
  refine tsum_congr fun j => ?_
  simp only [smul_apply,(D j).equal_marginals (M j) he MeasurableSet.univ]

variable [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [∀ j, Countable (ι j)] {w : X → ℝ} {Z : Set X} {label : X → J}

/-- Four masses.
Evaluate the two origins and two destinations under the weighted measure. -/
theorem image_masses (h : Measurable label) (hw : Integrable w ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    (he : MeasurableSet E) (hm : ∀ j, 1 ≤ M j) (m : ℝ) :
    let μ := joint D M label (initialWeight ν w Z)
    let L₁ := firstImage μ
    let L₂ := secondImage μ
    let T := mixture D M (fun j => ∫ v in (label ⁻¹' {j}) ∩ Z, w v ∂ν)
    L₁ (E ×ˢ univ ×ˢ univ) = ENNReal.ofReal (∫ v in E ∩ Z, w v ∂ν) ∧
    L₁ (univ ×ˢ E ×ˢ Ici m) = T (E ×ˢ univ ×ˢ Ici m) ∧
    L₂ (E ×ˢ univ ×ˢ univ) = T (E ×ˢ univ ×ˢ Ici 1) ∧
    L₂ (univ ×ˢ E ×ˢ Ici m) = if m ≤ 1 then T (E ×ˢ univ ×ˢ Ici 1) else 0 := by
  intro μ L₁ L₂ T
  have hf : μ.map Prod.fst = initialWeight ν w Z := joint_fst D M h _
  have hs : μ.map Prod.snd = T :=
    (joint_snd D M h _).trans (bind_eq_mixture D M h hw hn)
  obtain ⟨hu,hv⟩ := mixture_all D M (fun j => ∫ v in (label ⁻¹' {j}) ∩ Z, w v ∂ν) he hm
  change T _ = T _ at hu hv
  unfold L₁ L₂
  rw [first_origin μ he,first_destination μ he,second_origin μ he,
    second_destination μ he,hf,hs,initial_apply he hw hn,hu,hv]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Flows.Anosov.Records
