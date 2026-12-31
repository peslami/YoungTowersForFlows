module

public import Flows.Framework.Cancellation.TranslateBounds

/-! # Propagation of translate estimates through returns and box averages -/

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

/-- Section estimates in stable coordinates.
Uncovered points retain the input. On a covered section of
positive mass use the normalized mean, and on a null section
the defining integral vanishes. -/
theorem stableBox_bounds (h : Boxes.Geometry ν μ Z weights C α r B)
    (hm : Measurable (uncurry U)) (hb : ∀ p, TranslateBounds (U p) K L)
    (p : X × (ℕ → ι)) : TranslateBounds (V.stableBox B U p) K L := by
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have hs := fun s => h.sectionMean (V.E.K p.1) p.1 (fun y => U (p.1,y) s)
  by_cases hc : p.2 ∈ ⋃ i, B.slice p.1 i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have he : V.stableBox B U p =
        fun s => ∫ y, U (p.1,y) s ∂Boxes.pastMeasure (V.E.K p.1) (B.slice p.1 i) :=
      funext fun s => (hs s).inside i hi
    rw [he]
    by_cases hz : V.E.K p.1 (B.slice p.1 i) = 0
    · simp only [Boxes.pastMeasure,Measure.restrict_eq_zero.mpr hz,smul_zero,integral_zero_measure]
      have hk := (hb p).1.1
      have hl := ((hb p).2 1 one_pos).1
      simp only [one_mul] at hl
      exact ⟨by simp [HeightBound,hk],fun u hu => by
        simp [HeightBound,mul_nonneg hu.le hl]⟩
    have hw : Measurable (uncurry (fun y s => U (p.1,y) s)) :=
      hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact TranslateBounds.mean (Boxes.past_mass (pos_of_ne_zero hz)) hw (fun y => hb (p.1,y))
  have he : V.stableBox B U p = U p := funext fun s => (hs s).outside hc
  rw [he]
  exact hb p

/-- Partial averaging at unstable heights.
The input and output changes of origin preserve both estimates. -/
theorem partial_bounds (h : Boxes.Geometry ν μ Z weights C α r B)
    (hm : Measurable (uncurry U)) (hb : ∀ p, TranslateBounds (U p) K L)
    (p : X × (ℕ → ι)) : TranslateBounds (V.partialAverage B U p) K L := by
  have hs : Measurable (uncurry (V.stableCoordinates U)) :=
    hm.comp V.stable_coordinates_preserve.measurable
  have hg := V.stableBox_bounds h hs (fun z => (hb z).shift _) p
  unfold partialAverage
  simpa only [sub_eq_add_neg] using hg.shift (-T.B.shift p.1 (V.π p.2))

/-- Iterated entry profile.
The first block has length n. Each of the next i returns
is followed by a partial average in the same box family. -/
def entryIterate (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ) (n i : ℕ) :=
  (fun F => V.partialAverage B (V.transported F 1))^[i] (V.transported (V.atUnstable v) n)

/-- Full average of the entry iterate.
The stable transfer sees only the total number of returns. -/
theorem entryIterate_average (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (n i : ℕ) :
    V.SquareProfile (V.entryIterate B v n i) ∧
    uncurry (V.fullAverage (V.entryIterate B v n i)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer (i+n) v) :=
  V.iterate_entry (V.partial_preserves h) hv n i

/-- Uniform estimates through every return.
The derivative criterion applies at entry. Each return changes
the base point and translates the height with no change of constants. -/
theorem entryIterate_bounds (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (n i : ℕ) (p : X × (ℕ → ι)) :
    TranslateBounds (V.entryIterate B v n i p) C (C/a) := by
  induction i generalizing p with
  | zero =>
    have ht (z : X × (ℕ → ι)) : TranslateBounds (V.atUnstable v z) C (C/a) := by
      have hb := TranslateBounds.of_derivative (hv.height z.1)
        (hv.regular.1 z.1) (hv.regular.2.1 z.1)
      unfold atUnstable
      simpa only [sub_eq_add_neg] using hb.shift (-T.B.shift z.1 (V.π z.2))
    exact (ht ((backward T.B)^[n] p)).shift (elapsed tail V.previousTime n p.2)
  | succ i ih =>
    have hm := (V.entryIterate_average h hv n i).1.1
    unfold entryIterate
    rw [Function.iterate_succ_apply']
    exact V.partial_bounds h (V.measurable_transport hm 1)
      (fun z => (ih ((backward T.B)^[1] z)).shift (elapsed tail V.previousTime 1 z.2)) p

/-- Normalized translate difference.
Subtract the translate by the positive increment before scaling. -/
def entryDifference (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ)
    (n i : ℕ) (η t : ℝ) (p : X × (ℕ → ι)) (s : ℝ) :=
  t ^ (-η) * (V.entryIterate B v n i p s - V.entryIterate B v n i p (s+t))

/-- For Lemma 6.2. Two bounds for the normalized difference.
The uniform height estimate is effective at large increments
and the linear translation estimate at small increments. -/
theorem entryDifference_bounds (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (n i : ℕ) (η : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable (uncurry (V.entryDifference B v n i η t)) ∧
    ∀ p, HeightBound (V.entryDifference B v n i η t p)
      (t ^ (-η) * min (2*C) (t*(C/a))) := by
  have hm := (V.entryIterate_average h hv n i).1.1
  refine ⟨measurable_const.mul (hm.sub (hm.comp
    (measurable_fst.prodMk (measurable_snd.add measurable_const)))),fun p => ?_⟩
  exact (V.entryIterate_bounds h hv n i p).normalized
    (hm.comp (measurable_const.prodMk measurable_id)) ht η

end
end Flows.Framework.YoungStructure.Realization
