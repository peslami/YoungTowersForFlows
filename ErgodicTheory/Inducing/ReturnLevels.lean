module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Levels below a first return

For a point of the section retain its iterate of index j exactly when
none of the first j positive iterates has returned. The construction
uses preimages throughout, so no measurable inverse is needed.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.Inducing
variable {S : Type*} {f : S → S} {R B : Set S} {n : S → ℕ}

/-- Delay. The initial point may lie on the
rectangle. The test starts at the next iterate. -/
def delay (f : S → S) (R : Set S) (j : ℕ) : Set S :=
  {x | ∀ k < j, f^[k+1] x ∉ R}

/-- Remaining set. Test the final iterate against
a fixed measurable target. -/
def remaining (f : S → S) (R B : Set S) (j : ℕ) : Set S :=
  delay f R j ∩ (f^[j] ⁻¹' B)

/-- Delay recurrence. Separate the first positive
iterate from the subsequent ones. -/
theorem delay_succ (f : S → S) (R : Set S) (j : ℕ) :
    delay f R (j+1) = f ⁻¹' (delay f R j \ R) := by
  ext x
  constructor
  · intro h
    exact ⟨fun k hk => h (k+1) (Nat.succ_lt_succ hk), h 0 (Nat.succ_pos _)⟩
  · rintro ⟨h,hx⟩ (_|k) hk
    · exact hx
    · exact h k (Nat.lt_of_succ_lt_succ hk)

/-- Remaining set recurrence. The next time index
eliminates points already on the rectangle before pulling back. -/
theorem remaining_succ (f : S → S) (R B : Set S) (j : ℕ) :
    remaining f R B (j+1) = f ⁻¹' (remaining f R B j \ R) := by
  rw [remaining,delay_succ,remaining]
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

variable [MeasurableSpace S] {μ : Measure S}

/-- Measurable delay. The recurrence uses only
differences and preimages of measurable sets. -/
theorem delay_measurable (hf : Measurable f) (hr : MeasurableSet R) (j : ℕ) :
    MeasurableSet (delay f R j) := by
  induction j with
  | zero => simp [delay]
  | succ j ih => rw [delay_succ]; exact hf (ih.diff hr)

/-- Level measure. Restrict the measure on the
rectangle to departures whose return is still pending at this level. -/
noncomputable def level (μ : Measure S) (f : S → S) (R : Set S) (j : ℕ) : Measure S :=
  ((μ.restrict R).restrict (delay f R j)).map (f^[j])

/-- Mass balance. One step removes precisely the
mass of the current level in the target set. -/
theorem balance (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R)
    (hb : MeasurableSet B) (j : ℕ) :
    level μ f R j B + μ (remaining f R B (j+1)) = μ (remaining f R B j) := by
  have hm := delay_measurable hf.measurable hr j
  have he := hf.measurable.iterate j hb
  rw [level,Measure.map_apply (hf.measurable.iterate j) hb,Measure.restrict_apply he,
    Measure.restrict_apply (he.inter hm),remaining_succ,remaining,
    hf.measure_preimage (((hm.inter he).diff hr).nullMeasurableSet),
    inter_comm (f^[j] ⁻¹' B) (delay f R j)]
  exact measure_inter_add_sdiff _ hr

/-- Finite level sum. The remainder accounts for
the part of the target measure still to be recovered. -/
theorem partial_balance (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R)
    (hb : MeasurableSet B) (j : ℕ) :
    (∑ k ∈ Finset.range j, level μ f R k B) + μ (remaining f R B j) = μ B := by
  induction j with
  | zero => simp [remaining,delay]
  | succ j ih => rw [Finset.sum_range_succ,add_assoc,balance hf hr hb,ih]

variable [IsFiniteMeasure μ]

/-- Vanishing remainder. Apply the hitting hypothesis
at the next iterate to exclude an infinite delay. -/
theorem vanish (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R)
    (hit : ∀ᵐ x ∂μ, ∃ j : ℕ, f^[j] x ∈ R) (B : Set S) :
    Tendsto (fun j => μ (remaining f R B j)) atTop (𝓝 0) := by
  have hz : μ (⋂ j, delay f R j) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf.quasiMeasurePreserving.ae hit] with x hx
    obtain ⟨j,hj⟩ := hx
    exact fun h => mem_iInter.mp h (j+1) j (Nat.lt_succ_self _) hj
  have ha : Antitone (delay f R) := fun _ _ h _ hx k hk => hx k (hk.trans_le h)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun j => (delay_measurable hf.measurable hr j).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun j => measure_mono inter_subset_left)

/-- Reconstruction of the section measure. Sum the
level measures before integrating any observable. -/
theorem sum_levels (hf : MeasurePreserving f μ μ) (hr : MeasurableSet R)
    (hit : ∀ᵐ x ∂μ, ∃ j : ℕ, f^[j] x ∈ R) :
    Measure.sum (level μ f R) = μ := by
  refine Measure.ext fun B hb => ?_
  rw [Measure.sum_apply _ hb]
  have ht := (ENNReal.tendsto_nat_tsum (fun j => level μ f R j B)).add
    (vanish hf hr hit B)
  rw [add_zero] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr
    (fun j => (partial_balance hf hr hb j).symm))

end Flows.Framework.Inducing
