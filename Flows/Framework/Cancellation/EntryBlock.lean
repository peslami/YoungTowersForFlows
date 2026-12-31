module

public import Flows.Framework.Cancellation.HeightBlock

/-! # Interval cancellation along the entry iterates -/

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

variable {b : ℝ} {j : ℕ}

/-- Cancellation at entry.
For each positive index the smoothed amplitude occurs twice
with opposite signs at heights separated by the dyadic width. -/
theorem entry_block (T : YoungStructure ψ X Y ι) (hu : u.Amplitude γ 1)
    (w : Profile X Y) (Q : ℝ) (hj : 0 < j) (hb : 0 < b) (x : X) :
    HeightBound (heightBlock b (T.entry u w Q j x)) (2 * dyadicWidth Q j) := by
  have hr : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  have hi : Integrable (tentAverage (dyadicWidth Q j) (u.value x)) :=
    (u.average _ hr).height_integrable x
  have he := ((hu.height x).average (u.slice x) hr).endpoints
    (measurable_average (u.slice x) _) hi hb hr
  simp only [mul_one] at he
  have hw := block_shift he (T.B.shift x (u.output Q j).past)
  unfold entry
  simpa only [atStable,Profile.output_eq,heightOutput,hj.ne',ite_false,sub_zero] using hw

/-- Interval bound on each section.
The interval integral commutes with the normalized mean at
fixed future. Null sections again give the zero profile. -/
theorem stableBox_block (h : Boxes.Geometry ν μ Z weights D α r B)
    (hm : Measurable (uncurry U)) (hf : ∀ p, HeightBound (U p) K)
    (hb : ∀ p, HeightBound (heightBlock b (U p)) L) (p : X × (ℕ → ι)) :
    HeightBound (heightBlock b (V.stableBox B U p)) L := by
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have hs := fun s => h.sectionMean (V.E.K p.1) p.1 (fun y => U (p.1,y) s)
  by_cases hc : p.2 ∈ ⋃ i, B.slice p.1 i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have he : V.stableBox B U p =
        fun s => ∫ y, U (p.1,y) s ∂Boxes.pastMeasure (V.E.K p.1) (B.slice p.1 i) :=
      funext fun s => (hs s).inside i hi
    rw [he]
    by_cases hz : V.E.K p.1 (B.slice p.1 i) = 0
    · simp [Boxes.pastMeasure,Measure.restrict_eq_zero.mpr hz,heightBlock,HeightBound,(hb p).1]
    have hw : Measurable (uncurry (fun y s => U (p.1,y) s)) :=
      hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact block_mean (Boxes.past_mass (pos_of_ne_zero hz)) hw
      (fun y => hf (p.1,y)) (fun y => hb (p.1,y))
  have he : V.stableBox B U p = U p := funext fun s => (hs s).outside hc
  rw [he]
  exact hb p

/-- Return to unstable heights.
Apply the section estimate between the two changes of origin. -/
theorem partial_block (h : Boxes.Geometry ν μ Z weights D α r B)
    (hm : Measurable (uncurry U)) (hf : ∀ p, HeightBound (U p) K)
    (hb : ∀ p, HeightBound (heightBlock b (U p)) L) (p : X × (ℕ → ι)) :
    HeightBound (heightBlock b (V.partialAverage B U p)) L := by
  have hs : Measurable (uncurry (V.stableCoordinates U)) :=
    hm.comp V.stable_coordinates_preserve.measurable
  have ht (z : X × (ℕ → ι)) : HeightBound (V.stableCoordinates U z) K := by
    apply (hf z).translated (a := -T.B.shift z.1 (V.π z.2))
    exact Eventually.of_forall fun s => by simp [stableCoordinates]
  have hg := V.stableBox_block h hs ht (fun z => block_shift (hb z) _) p
  unfold partialAverage
  simpa only [sub_eq_add_neg] using block_shift hg (-T.B.shift p.1 (V.π p.2))

/-- Interval cancellation at every depth.
Neither the initial returns nor the subsequent partial
averages increase the endpoint bound. -/
theorem entryIterate_block (h : Boxes.Geometry ν μ Z weights D α r B)
    (hu : u.Amplitude γ 1) (hj : 0 < j) (hb : 0 < b)
    (hv : EntryEstimates T (T.entry u w Q j) γ C (dyadicWidth Q j))
    (n i : ℕ) (p : X × (ℕ → ι)) :
    HeightBound (heightBlock b (V.entryIterate B (T.entry u w Q j) n i p))
      (2 * dyadicWidth Q j) := by
  induction i generalizing p with
  | zero =>
    have ht (z : X × (ℕ → ι)) :
        HeightBound (heightBlock b (V.atUnstable (T.entry u w Q j) z)) (2 * dyadicWidth Q j) := by
      unfold atUnstable
      simpa only [sub_eq_add_neg] using
        block_shift (entry_block T hu w Q hj hb z.1) (-T.B.shift z.1 (V.π z.2))
    exact block_shift (ht ((backward T.B)^[n] p)) (elapsed tail V.previousTime n p.2)
  | succ i ih =>
    have hm := (V.entryIterate_average h hv n i).1.1
    unfold entryIterate
    rw [Function.iterate_succ_apply']
    apply V.partial_block h (V.measurable_transport hm 1) (K := C)
    · intro z
      exact ((V.entryIterate_bounds h hv n i ((backward T.B)^[1] z)).shift
        (elapsed tail V.previousTime 1 z.2)).1
    exact fun z => block_shift (ih ((backward T.B)^[1] z)) (elapsed tail V.previousTime 1 z.2)

end
end Flows.Framework.YoungStructure.Realization
