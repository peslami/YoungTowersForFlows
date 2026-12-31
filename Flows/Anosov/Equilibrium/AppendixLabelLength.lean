module

public import Flows.Anosov.Equilibrium.AppendixIntervalPowers

/-! # Length bounds in the two transverse labels -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}
open Equilibrium Transverse
variable {I : Set ℝ} {ν : Measure ℝ} {p : ℝ → ℝ} {l L : ℝ}

/-- Interior of the image interval.
The intermediate labels giving strict intermediate values lie in the open interval. -/
theorem LabelArc.open_image (h : LabelArc p I l L) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) : uIoo (p x) (p y) ⊆ p '' Ioo x y := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := (h.image hx hy hxy).2 (Ioo_subset_Icc_self hz)
  refine ⟨w,⟨hw.1.lt_of_ne ?_,hw.2.lt_of_ne ?_⟩,rfl⟩
  · rintro rfl
    exact left_notMem_uIoo hz
  rintro rfl
  exact right_notMem_uIoo hz

/-- Length comparison on a coordinate interval.
Transfer the geometric measure of a plaque by its arclength parametrization.
The upper and lower bounds include intervals with either endpoint convention. -/
theorem LabelArc.length [IsFiniteMeasure ν] (h : LabelArc p I l L)
    (ha : 0 < a) (hr : 0 < r) (ht : D.ArcTranslation)
    (hm : ∀ E ⊆ I, OrdConnected E → MeasurableSet E →
      ν E = D.leafMeasure ha (potential A) 0 r (p '' E)) :
    LengthBounds ν I := by
  obtain ⟨c,C,hc,hC,g⟩ := geometric_length A ha hr
  have hl := h.lower
  have hL := h.upper
  refine ⟨c*l,C*(2*L),by positivity,by positivity,?_⟩
  intro E he ho hb
  rcases E.eq_empty_or_nonempty with rfl|hn
  · simp
  let x := sInf E
  let y := sSup E
  have h₁ := h.compact.bddBelow.mono he
  have h₂ := h.compact.bddAbove.mono he
  have hxy : x ≤ y := csInf_le_csSup hn h₁ h₂
  have hx : x ∈ I := closure_minimal he h.compact.isClosed (csInf_mem_closure hn h₁)
  have hy : y ∈ I := closure_minimal he h.compact.isClosed (csSup_mem_closure hn h₂)
  have hu : uIoo (p x) (p y) ⊆ p '' E := (h.open_image hx hy hxy).trans
    (image_mono (inside ho hn))
  have hv : p '' E ⊆ closedBall (p x) (L*(y-x)) := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z ∈ Icc x y := Transverse.endpoints h₁ h₂ hz
    refine (h.bounds _ (he hz) _ hx).2.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz'.1)]
    linarith [hz'.2]
  have hp := (h.bounds _ hx _ hy).1
  rw [dist_comm x y,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),
    dist_comm (p x),Real.dist_eq] at hp
  rw [length_eq ho hn h₁ h₂]
  change c*l*(y-x) ≤ _ ∧ _ ≤ C*(2*L)*(y-x)
  constructor
  · have hi := (g D ht (uIoo (p x) (p y)) measurableSet_Ioo).1.trans
      ((measure_mono hu).trans_eq (hm E he ho hb).symm)
    rw [volume_uIoo,← ENNReal.ofReal_mul hc.le] at hi
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp hc.le).trans ((ENNReal.toReal_ofReal
      (mul_nonneg hc.le (abs_nonneg _))).symm.trans_le (ENNReal.toReal_mono (measure_ne_top ν E) hi))
  have hi := (hm E he ho hb).trans_le ((measure_mono hv).trans
    (g D ht _ measurableSet_closedBall).2)
  rw [volume_closedBall,← ENNReal.ofReal_mul hC.le] at hi
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans ?_
  rw [ENNReal.toReal_ofReal (by have := sub_nonneg.mpr hxy; positivity)]
  exact le_of_eq (by ring)

end Flows.Anosov.Flow.LeafDistance
