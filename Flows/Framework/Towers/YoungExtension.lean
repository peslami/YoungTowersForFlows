module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement

/-! # The extension determined by the Young data

There is at least one strip and at least one natural extension. The
cylinder formula forces the same joint measure in every extension,
so the coding hypothesis concerns just one symbolic marginal.
-/

@[expose] public section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace Flows.Framework
open Tower Past
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {ν : Measure X} {ζ : ℝ}

/-- Uniqueness of the extension measure. Agreement
on every cylinder gives agreement at every future before integration. -/
theorem NaturalExtension.unique_measure [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    (E G : NaturalExtension B q F A ν ζ) : E.m = G.m := by
  let _ : IsMarkovKernel E.K := ⟨fun x => ⟨E.normalized x⟩⟩
  let _ : IsMarkovKernel G.K := ⟨fun x => ⟨G.normalized x⟩⟩
  rw [E.disintegration, G.disintegration]
  apply Measure.compProd_congr
  refine Eventually.of_forall fun x => Past.measure_ext fun a n => ?_
  exact (E.cylinders x a n).trans (G.cylinders x a n).symm

variable [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M}

namespace YoungStructure
variable (T : YoungStructure ψ X Y ι)

/-- Partial future map. Its domain is exactly
the union of the strips, including any overlaps. -/
def partialMap : PartialReturn X :=
  ⟨T.F,T.B.timeS,⋃ i, T.A i,T.c,T.positive,T.lower⟩

include T in
/-- Nonempty alphabet. A full-measure union of
strips in a space of mass one cannot be empty. -/
theorem alphabet : Nonempty ι := by
  by_contra he
  have h := ae_iff.mp T.strips.cover
  have hu : {x | x ∉ ⋃ i, T.A i} = univ := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_univ,iff_true]
    exact fun ⟨i,_⟩ => he ⟨i⟩
  rw [hu,T.mass] at h
  exact one_ne_zero h

/-- Existence for the Young data. Apply the natural
extension construction with the original exponent. -/
theorem extension : Nonempty (NaturalExtension T.B T.q T.F T.A T.ν T.ζ) := by
  let _ := T.countable
  let _ := T.symbols
  let _ := T.alphabet
  let _ := T.support
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  exact T.strips.exists_naturalExtension T.distortion T.mass

/-- Stable contraction. Its geometric constants
are those from the two plaque metrics. -/
theorem stable_contraction : StableContraction T.B T.lam :=
  ⟨T.distortion.factor.le,T.distortion.strict,T.past.2.2.2,T.contract⟩

/-- Geometric strip estimates. The real clock identity
at each inverse branch yields the time relation for the displacement. -/
theorem strip_estimates : StripEstimates T.B T.lam T.ζ T.C where
  positive := T.distortion.factor
  strict := T.distortion.strict
  exponent := T.distortion.exponent
  diameter := T.past.2.2.2
  time i x y := by
    rw [T.clock i _ (T.strips.inside i x) y, T.strips.right]
  contract := T.contract
  regular := T.regular

/-- Return count on the suspension. The comparison
with the partial future map holds simultaneously at every nonnegative
time on a common set of full measure. -/
theorem count_eq (E : NaturalExtension T.B T.q T.F T.A T.ν T.ζ)
    {D : Suspension (X × (ℕ → ι))} (hD : MeasurePreserving D.R E.m E.m)
    (hf : D.R =ᵐ[E.m] forward T.F E.label)
    (hr : D.r =ᵐ[E.m] (fun p => T.B.timeS p.1)) :
    ∀ᵐ p ∂E.m, ∀ t : ℝ, 0 ≤ t → D.count p t = T.partialMap.count p.1 t := by
  have hm : MeasurePreserving Prod.fst E.m T.ν := ⟨measurable_fst,E.marginal⟩
  exact T.partialMap.agreement D hD Prod.fst
    (hf.mono fun _ he => congrArg Prod.fst he) hr
    (hm.quasiMeasurePreserving.ae T.strips.cover)

end YoungStructure
end Flows.Framework
