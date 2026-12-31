module

public import ErgodicTheory.NaturalExtension.PastKernel
public import ErgodicTheory.NaturalExtension.Normalize

/-! # Invariance under the backward return

At a fixed future, split the integral by the most recent strip and
remove that strip from the past. The resulting sum is exactly the
strip change-of-variables formula for the future marginal.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace Flows.Framework.Past

variable {ι X Y : Type*} {B : BranchData X Y ι} {q : ι → X → ℝ}

/-- Backward return. Read the most recent strip
and apply its inverse branch to the future. -/
def backward (B : BranchData X Y ι) (p : X × (ℕ → ι)) : X × (ℕ → ι) :=
  (B.inverse (p.2 0) p.1, tail p.2)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    [MeasurableSpace X] {K : X → Measure (ℕ → ι)}

/-- Measurability of the backward return. Countability
of the strips allows a separate test for each head symbol. -/
theorem measurable_backward (hf : ∀ i, Measurable (B.inverse i)) :
    Measurable (backward B) := by
  have hi : Measurable (Function.uncurry B.inverse) :=
    measurable_from_prod_countable_right hf
  exact (hi.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk
    measurable_fst)).prodMk (measurable_tail.comp measurable_snd)

variable [Nonempty ι]

omit [MeasurableSpace X] in
/-- Vertical sections of the preimage. Each summand
belongs to just one head symbol. -/
theorem CylinderMass.section (h : CylinderMass B q K) (hq : ∀ i x, 0 < q i x)
    (x : X) (S : Set X) {T : Set (ℕ → ι)} (ht : MeasurableSet T) :
    K x (Prod.mk x ⁻¹' (backward B ⁻¹' (S ×ˢ T))) =
      ∑' i, ENNReal.ofReal (q i x) *
        (S.indicator (fun z => K z T)) (B.inverse i x) := by
  classical
  let U (i : ι) : Set (ℕ → ι) :=
    if B.inverse i x ∈ S then tail ⁻¹' T ∩ {u | u 0 = i} else ∅
  have hmem (u : ℕ → ι) (i : ι) :
      u ∈ U i ↔ B.inverse i x ∈ S ∧ tail u ∈ T ∧ u 0 = i := by
    by_cases hi : B.inverse i x ∈ S <;> simp [U,hi]
  have he : Prod.mk x ⁻¹' (backward B ⁻¹' (S ×ˢ T)) = ⋃ i, U i := by
    ext u
    simp [backward,hmem]
  have hu (i : ι) : MeasurableSet (U i) := by
    unfold U
    split
    · exact (measurable_tail ht).inter ((measurable_pi_apply (X := fun _ : ℕ => ι) 0) (measurableSet_singleton i))
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact disjoint_left.mpr fun u a b =>
      hij ((hmem u i |>.mp a).2.2.symm.trans (hmem u j |>.mp b).2.2)
  rw [he, measure_iUnion hd hu]
  apply tsum_congr
  intro i
  by_cases hi : B.inverse i x ∈ S
  · rw [indicator_of_mem hi]
    have hstep := congrArg (fun μ : Measure (ℕ → ι) => μ T) (h.remove_head hq x i)
    rw [Measure.map_apply measurable_tail ht, Measure.restrict_apply (measurable_tail ht),
      smul_apply,smul_eq_mul] at hstep
    simpa only [U,ite_eq_left hi] using hstep
  · simp [U,hi]

variable {F : X → X} {A : ι → Set X} {ν : Measure X}

/-- Kernel of pasts. The cylinder formula fixes
this kernel uniquely at every future. -/
noncomputable def CylinderMass.kernel (h : CylinderMass B q K)
    (g : StripLaw B q F A ν) : Kernel X (ℕ → ι) where
  toFun := K
  measurable' := h.measurable g.inverse g.measurable

/-- Normalization of the kernel. Its mass is one
at every initial future. -/
instance CylinderMass.kernel_normalized (h : CylinderMass B q K)
    (g : StripLaw B q F A ν) : IsMarkovKernel (h.kernel g) :=
  ⟨fun x => ⟨h.mass x⟩⟩

variable [IsFiniteMeasure ν]

/-- Invariance of the backward return. The initial
integration in pasts uses the kernel depending on the future. -/
theorem CylinderMass.backward_preserves (h : CylinderMass B q K)
    (g : StripLaw B q F A ν) :
    MeasurePreserving (backward B) (ν ⊗ₘ h.kernel g) (ν ⊗ₘ h.kernel g) := by
  have hb := measurable_backward g.inverse
  refine ⟨hb,Measure.ext_prod ?_⟩
  intro S T hs ht
  rw [Measure.map_apply hb (hs.prod ht), Measure.compProd_apply (hb (hs.prod ht)),
    Measure.compProd_apply_prod hs ht]
  let f := S.indicator (fun x => K x T)
  have hf : Measurable f :=
    ((Measure.measurable_coe ht).comp (h.measurable g.inverse g.measurable)).indicator hs
  calc
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (q i x) * f (B.inverse i x) ∂ν :=
      lintegral_congr fun x => h.section g.positive x S ht
    _ = ∫⁻ x, f x ∂ν := g.sum_integral _ hf
    _ = _ := lintegral_indicator hs _

end Flows.Framework.Past
