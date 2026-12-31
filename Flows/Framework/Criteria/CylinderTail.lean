module

public import Flows.Framework.Criteria.CylinderData
public import Flows.Framework.Criteria.SingleBox

/-! # Cylinder distortion and the tail of the stopping factor -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}
variable {d : X → X → ℝ} {C c η K : ℝ} {m : Measure Y}

namespace Comparable
variable (h : Comparable T m d width lam κ η C c)
include h

/-- Separated futures of positive product measure.
A fixed pair of pasts detects a nonzero displacement.
Continuity in the futures produces a measurable separated set
even without assuming measurability of the auxiliary distance. -/
theorem separated :
    ∃ a : ℝ, 0 < a ∧ ∃ S : Set (X × X), MeasurableSet S ∧
      0 < (T.ν.prod T.ν) S ∧ ∀ q ∈ S, a ≤ d q.1 q.2 := by
  let _ := T.future.1
  let _ := T.future.2.1
  let _ := T.support
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨x,z,hz⟩ := h.pair
  obtain ⟨⟨y,v⟩,hp⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.ofReal_pos.mpr h.positive).trans_le (h.large x z)).ne'
  change c*d x z ≤ |displacement T.B.shift x z y v| at hp
  have hc := h.positive
  have hC := h.constant
  let S := {q : X × X | c/2 < |displacement T.B.shift q.1 q.2 y v|}
  have ho : IsOpen S := by
    have hu := continuous_shift T.B.shift T.distortion.exponent T.regular
    exact isOpen_lt continuous_const (((((hu v).comp continuous_snd).sub
      ((hu v).comp continuous_fst)).sub ((hu y).comp continuous_snd)).add
        ((hu y).comp continuous_fst)).abs
  have hx : (x,z) ∈ S := (show c/2 < c*d x z by nlinarith).trans_le hp
  refine ⟨c/2/C,by positivity,S,ho.measurableSet,ho.measure_pos _ ⟨_,hx⟩,?_⟩
  intro q hq
  have hd : 0 ≤ d q.1 q.2 := by
    rcases eq_or_ne q.1 q.2 with he | he
    · rw [he,h.zero]
    exact (h.separates _ _ he).le
  rw [div_le_iff₀' hC]
  exact (show c/2 < _ from hq).le.trans ((h.size _ _ y v).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one dist_nonneg (T.past.2.2.2 y v) h.holder.le)))

/-- All positive radii.
For radii above one use the total mass bound. -/
theorem tail_all (s : ℝ) (hs : 0 < s) :
    T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal ((C+1)*s^κ) := by
  rcases le_total s 1 with he | he
  · exact (h.tail s hs he).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  refine (measure_mono (subset_univ _)).trans ?_
  rw [T.mass,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (by linarith [h.constant]) (Real.one_le_rpow he h.exponent.le))

/-- Measure of the stopping set in one cylinder.
The first symbol after the word belongs to a union of small
strips. The Gibbs constant is uniform in the word. -/
theorem exit_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ r : ℝ, 0 < r → ∀ w : List ι,
      T.ν (exitSet T width r w) ≤ ENNReal.ofReal E *
        ENNReal.ofReal ((r/width w)^κ) * T.ν (wordStrip T.F T.A w) := by
  let _ := T.countable
  obtain ⟨J,hJ,hj⟩ := T.word_comparison
  have hc := h.positive
  have hC := h.constant
  refine ⟨J*((C+1)*(c⁻¹)^κ),by positivity,?_⟩
  intro r hr w
  have hw := h.sizes.positive w
  let s := c⁻¹ * (r/width w)
  let U := ⋃ i, ⋃ (_ : width [i] < s), T.A i
  have hm : MeasurableSet U := MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => T.strips.sets i
  have he : exitSet T width r w ⊆ wordStrip T.F T.A w ∩ T.F^[w.length] ⁻¹' U := by
    rintro x ⟨hx,_,i,hi,hb⟩
    have hl : width [i] < s := by
      unfold s
      rw [← div_eq_inv_mul,lt_div_iff₀ hc,lt_div_iff₀ hw]
      exact (show width [i]*c*width w = c*width w*width [i] by ring).trans_lt
        ((h.child w i).trans_lt hb)
    exact ⟨hx,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hl,hi.1⟩⟩⟩
  refine ((measure_mono he).trans (hj w |>.2 U hm).1).trans
    ((mul_le_mul_right (h.tail_all s (by unfold s; positivity)) _).trans_eq ?_)
  unfold s
  rw [Real.mul_rpow (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ring

end Comparable

end Cylinders
end
end Flows.Framework
