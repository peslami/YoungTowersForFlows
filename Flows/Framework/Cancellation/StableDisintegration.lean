module

public import Flows.Framework.Profiles.EntryPointwise
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Disintegration at fixed future and height -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory

/-- Past measure at fixed height.
Use the conditional measure at the future coordinate, independent
of the height over the stable origin. -/
def heightKernel : ProbabilityTheory.Kernel (X × ℝ) (ℕ → ι) :=
  V.E.K.comap Prod.fst measurable_fst

/-- Normalization at each height.
The mass of the conditional measure is one at every future. -/
instance heightKernel_normalized : IsMarkovKernel V.heightKernel :=
  ⟨fun p => ⟨by rw [heightKernel,ProbabilityTheory.Kernel.comap_apply,V.E.normalized]⟩⟩

/-- Reordering coordinates.
Move height to the last position after integrating over the past. -/
def pastFirst (p : (X × ℝ) × (ℕ → ι)) : (X × (ℕ → ι)) × ℝ :=
  ((p.1.1,p.2),p.1.2)

/-- Product disintegration.
At fixed height the joint base measure disintegrates over the
future. Interchanging the outer two integrals gives the claim. -/
theorem past_first_preserves :
    MeasurePreserving pastFirst ((T.ν.prod volume).compProd V.heightKernel)
      (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsMarkovKernel V.E.K := ⟨fun x => ⟨V.E.normalized x⟩⟩
  have hp : Measurable (pastFirst (X := X) (ι := ι)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  refine ⟨hp,Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  have h : Measurable (fun a => f (pastFirst a)) := hf.comp hp
  rw [lintegral_map hf hp,Measure.lintegral_compProd h,
    lintegral_prod_symm _ (h.lintegral_kernel_prod_right'
      (κ := V.heightKernel)).aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  have hs : Measurable (fun p => f (p,s)) := hf.comp (measurable_id.prodMk measurable_const)
  rw [V.E.disintegration,Measure.lintegral_compProd hs]
  simp only [heightKernel,ProbabilityTheory.Kernel.comap_apply,pastFirst]

/-- Average in stable coordinates.
The input and the output use heights over stable origins. -/
def stableMean (U : X × (ℕ → ι) → ℝ → ℝ) (x : X) (s : ℝ) :=
  ∫ y, U (x,y) s ∂V.E.K x

/-- Measurable stable average.
Carry the height through the integration as a parameter. -/
theorem measurable_stableMean (hm : Measurable (uncurry U)) :
    Measurable (uncurry (V.stableMean U)) := by
  have he := (hm.comp V.past_first_preserves.measurable).stronglyMeasurable
  have hj := he.integral_kernel_prod_right' (κ := V.heightKernel)
  simp only [heightKernel,ProbabilityTheory.Kernel.comap_apply] at hj
  exact hj.measurable

/-- Integrating the stable average.
An integrable profile has integrable sections over the past at
almost every future and height. Its integral is preserved. -/
theorem integral_stableMean (hi : Integrable (uncurry U) (V.E.m.prod volume)) :
    (∀ᵐ p ∂T.ν.prod (volume : Measure ℝ), Integrable (fun y => U (p.1,y) p.2) (V.E.K p.1)) ∧
    Integrable (uncurry (V.stableMean (fun p s => |U p s|))) (T.ν.prod volume) ∧
    (∫ p, uncurry (V.stableMean U) p ∂T.ν.prod volume) =
      ∫ p, uncurry U p ∂V.E.m.prod volume := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have hp := V.past_first_preserves
  have hj := hp.integrable_comp_of_integrable hi
  obtain ⟨hs,ht⟩ := (Measure.integrable_compProd_iff hj.aestronglyMeasurable).mp hj
  have he := Measure.integral_compProd hj
  simp only [heightKernel,ProbabilityTheory.Kernel.comap_apply,Real.norm_eq_abs] at hs ht he
  refine ⟨hs,ht,he.symm.trans ?_⟩
  have hw := integral_map hp.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hp.map_eq.le)
  rw [hp.map_eq] at hw
  exact hw.symm

end
end Flows.Framework.YoungStructure.Realization
