module

public import Flows.Framework.Cancellation.EndpointAverage

/-! # Exact decomposition of the paired gap -/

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
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

variable {p : (X × X) × (ℕ → ι)}

/-- Gap after the common return.
Both profiles use the same new past and the same height. -/
def nextGap (T : YoungStructure ψ X Y ι) (U : X × (ℕ → ι) → ℝ → ℝ) :=
  pairGap U ∘ pairBack T ∘ replacedPair

/-- Two translations on a common past.
Insert the second endpoint at the first height. The
intermediate term cancels between the two differences. -/
theorem common_gap (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K)
    (p : (X × X) × (ℕ → ι)) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      (∫ y, V.returnedValue U (pairEndpoint false p) y s ∂V.pairChoice B p) -
      (∫ y, V.returnedValue U (pairEndpoint true p) y s ∂V.pairChoice B p) =
        V.commonMean B (nextGap T U) p s + V.commonMean B (V.partnerDelta U) p s := by
  let m := V.pairChoice B p
  let _ : IsFiniteMeasure m := ⟨(V.pairChoice_mass h p).trans_lt ENNReal.one_lt_top⟩
  let A := V.returnedValue U (pairEndpoint false p)
  let B' := V.returnedValue U (pairEndpoint true p)
  let F := fun y s => U (backward T.B (p.1.2,y)) (s + V.returnShift p.1.1 p.2 y)
  have hi : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y => A y s) m :=
    V.returned_integrable hu hb hk (pairEndpoint false p) p.1.1
  have hj : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y => B' y s) m :=
    V.returned_integrable hu hb hk (pairEndpoint true p) p.1.2
  filter_upwards [hi,hj,V.returned_integrable (μ := m) hu hb hk (pairEndpoint false p) p.1.2]
    with s ha hb' hf
  change Integrable (fun y => F y s) m at hf
  have hx : V.commonMean B (nextGap T U) p s = (∫ y, A y s ∂m) - ∫ y, F y s ∂m := by
    rw [← integral_sub ha hf]
    rfl
  have hy : V.commonMean B (V.partnerDelta U) p s = (∫ y, F y s ∂m) - ∫ y, B' y s ∂m := by
    rw [← integral_sub hf hb']
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change F y s - U (backward T.B (p.1.2,y))
      (s + V.returnShift p.1.1 p.2 y + (V.returnShift p.1.2 p.2 y -
        V.returnShift p.1.1 p.2 y)) = F y s - U (backward T.B (p.1.2,y))
          (s + V.returnShift p.1.2 p.2 y)
    rw [add_assoc,add_sub_cancel]
  rw [hx,hy,sub_add_sub_cancel]

/-- One step of the gap recurrence.
At separation only the old gap remains. On continuing
pairs retain the new gap, the change of partner and the
two signed remainders. -/
theorem gap_step (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n i : ℕ) (η : ℝ) (ht : 0 < t) (p : (X × X) × (ℕ → ι)) :
    let U := V.entryDifference B v n (i+1) η t
    let W := V.entryDifference B v n i η t
    ∀ᵐ s ∂(volume : Measure ℝ), pairGap U p s =
      (separatedPairs B).indicator (pairGap U) p s +
      (V.commonMean B (nextGap T W) p s + (V.commonMean B (V.partnerDelta W) p s +
        (V.lossMean B false W p s - V.lossMean B true W p s))) := by
  classical
  intro U W
  by_cases hp : p ∈ separatedPairs B
  · have he : V.pairChoice B p = 0 := by rw [V.pairChoice_else hp.1,ite_eq_right hp.2]
    have hl (j) : V.pairLoss B j p = 0 := by rw [pairLoss,dite_eq_right hp.1]
    exact Eventually.of_forall fun s => by
      simp [indicator_of_mem hp,commonMean,lossMean,he,hl]
  obtain ⟨hm,hw⟩ := V.entryDifference_bounds h hv n i η ht
  filter_upwards [V.endpoint_difference h hv hc hp false n i η t,
    V.endpoint_difference h hv hc hp true n i η t,V.common_gap h hm hw (by positivity) p]
    with s hs hz he
  rw [indicator_of_notMem hp,Pi.zero_apply,zero_add]
  unfold pairGap U
  rw [hs.2,hz.2]
  unfold W
  linarith

end
end Flows.Framework.YoungStructure.Realization
