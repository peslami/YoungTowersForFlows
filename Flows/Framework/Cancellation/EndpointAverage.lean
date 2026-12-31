module

public import Flows.Framework.Cancellation.PartnerMean

/-! # A return followed by the two endpoint averages -/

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

/-- Projection of the replacement.
The past marginal gives the plaque mean, including at a
point outside all boxes. -/
theorem replacement_mean (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (z : X × (ℕ → ι)) (f : (ℕ → ι) → ℝ) :
    B.plaqueMean (V.E.K z.1) z.1 f z.2 = ∫ y, f y ∂(V.replacePast B z).map Prod.snd := by
  classical
  let _ := T.symbols
  let _ : IsFiniteMeasure (V.E.K z.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have hw := h.sectionMean (V.E.K z.1) z.1 f
  unfold replacePast
  split
  next hi =>
    have hm : Measurable (Prod.mk z.1 : (ℕ → ι) → X × (ℕ → ι)) :=
      measurable_const.prodMk measurable_id
    rw [hw.inside hi.choose hi.choose_spec,Measure.map_map measurable_snd hm,
      show Prod.snd ∘ (Prod.mk z.1 : (ℕ → ι) → X × (ℕ → ι)) = id from rfl,Measure.map_id]
  next hi =>
    have hc : z.2 ∈ (⋃ i, B.slice z.1 i)ᶜ := fun he => hi (mem_iUnion.mp he)
    rw [hw.outside hc,Measure.map_dirac' measurable_snd,integral_dirac]

/-- Value after a return.
Keep the replacement past as an argument until the
common part and the remainder have been separated. -/
def returnedValue (U : X × (ℕ → ι) → ℝ → ℝ) (z : X × (ℕ → ι))
    (y : ℕ → ι) (s : ℝ) :=
  U (backward T.B (z.1,y)) (s + V.returnShift z.1 z.2 y)

/-- Continuing endpoint formula.
For each continuing pair, integrate the returned value
against the sum of the two parts of its replacement. -/
theorem endpoint_average (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hp : p ∉ separatedPairs B) (j : Bool) (U : X × (ℕ → ι) → ℝ → ℝ) (s : ℝ) :
    V.partialAverage B (V.transported U 1) (pairEndpoint j p) s =
      ∫ y, V.returnedValue U (pairEndpoint j p) y s ∂(V.pairChoice B p + V.pairLoss B j p) := by
  have hm : Measurable (Prod.mk (pairEndpoint j p).1 : (ℕ → ι) → X × (ℕ → ι)) :=
    measurable_const.prodMk measurable_id
  unfold partialAverage stableBox
  rw [V.replacement_mean h,← V.pairLoss_add h j hp,Measure.map_map measurable_snd hm,
    show Prod.snd ∘ (Prod.mk (pairEndpoint j p).1 : (ℕ → ι) → X × (ℕ → ι)) = id from rfl,
    Measure.map_id]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [stableCoordinates,transported,iterate_one,elapsed,add_zero,returnedValue,returnShift]
  congr 1
  ring

/-- Integrable returned sections.
At each fixed original endpoint almost every height admits
integration against any prescribed finite past measure. -/
theorem returned_integrable [IsFiniteMeasure μ] (hu : Measurable (uncurry U))
    (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K) (z : X × (ℕ → ι)) (x : X) :
    ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y =>
      U (backward T.B (x,y)) (s + V.returnShift z.1 z.2 y)) μ := by
  let F := fun y s => U (backward T.B (x,y)) (s + V.returnShift z.1 z.2 y)
  let _ := T.symbols
  let _ := T.countable
  have ht : Measurable (V.returnShift z.1 z.2) :=
    V.measurable_returnShift.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (uncurry (F)) :=
    hu.comp (((measurable_backward T.strips.inverse).comp
      (measurable_const.prodMk measurable_fst)).prodMk (measurable_snd.add (ht.comp measurable_fst)))
  have hw (y) : HeightBound (F y) K :=
    (hb (backward T.B (x,y))).translated (a := -V.returnShift z.1 z.2 y)
      (Eventually.of_forall fun s => by simp [F])
  filter_upwards [(HeightBound.product (m := μ) hm hw hk).1.prod_left_ae] with s hs
  have he : Measurable (fun y => F y s) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact ((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr hs).integrable (by norm_num)

/-- Endpoint recurrence.
At almost every height the normalized difference commutes
with the replacement. The second term is the density error. -/
theorem endpoint_difference (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C)
    (hp : p ∉ separatedPairs B) (j : Bool) (n i : ℕ) (η t : ℝ) :
    let W := V.entryDifference B v n i η t
    ∀ᵐ s ∂(volume : Measure ℝ),
      Integrable (fun y => V.returnedValue W (pairEndpoint j p) y s) (V.pairChoice B p) ∧
      V.entryDifference B v n (i+1) η t (pairEndpoint j p) s =
        (∫ y, V.returnedValue W (pairEndpoint j p) y s ∂V.pairChoice B p) +
          V.lossMean B j W p s := by
  intro W
  let _ : IsFiniteMeasure (V.pairChoice B p) :=
    ⟨(V.pairChoice_mass h p).trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (V.pairLoss B j p) :=
    ⟨(V.pairLoss_mass h j p).trans_lt ENNReal.one_lt_top⟩
  let m := V.pairChoice B p + V.pairLoss B j p
  let F := V.returnedValue (V.entryIterate B v n i) (pairEndpoint j p)
  have hi : ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun y => F y s) m :=
    V.returned_integrable (V.entryIterate_average h hv n i).1.1
      (fun z => (V.entryIterate_bounds h hv n i z).1) hc (pairEndpoint j p) (pairEndpoint j p).1
  have he : V.entryIterate B v n (i+1) =
      V.partialAverage B (V.transported (V.entryIterate B v n i) 1) := by
    rw [entryIterate,iterate_succ_apply']
    rfl
  filter_upwards [hi,(measurePreserving_add_right volume t).quasiMeasurePreserving.ae hi]
    with s hs ht
  have hw : (fun y => V.returnedValue W (pairEndpoint j p) y s) =
      fun y => t^(-η) * (F y s - F y (s+t)) := by
    funext y
    simp only [returnedValue,W,entryDifference,F,add_right_comm s t]
  have hj : Integrable (fun y => V.returnedValue W (pairEndpoint j p) y s) m := by
    rw [hw]
    exact (hs.sub ht).const_mul _
  have hx := integrable_add_measure.mp hj
  refine ⟨hx.1,?_⟩
  change _ = _ + ∫ y, V.returnedValue W (pairEndpoint j p) y s ∂V.pairLoss B j p
  rw [← integral_add_measure hx.1 hx.2,hw,integral_const_mul,integral_sub hs ht]
  unfold entryDifference
  rw [he,V.endpoint_average h hp,V.endpoint_average h hp]

end
end Flows.Framework.YoungStructure.Realization
