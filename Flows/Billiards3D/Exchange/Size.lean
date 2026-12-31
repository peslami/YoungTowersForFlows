import Flows.Billiards3D.Exchange.Back
import Flows.Billiards3D.Exchange.Flux
import Flows.Billiards3D.Exchange.Cover

/-! # Size -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
namespace Cutoff

local notation "X" => E3 × E3
variable {c : TableConst} {x y : X} {s A : ℝ}
open scoped ENNReal

/-- Section states failing at least one of the three clearance tests. -/
def small (hT : T.FiniteHorizon) (s : ℝ) : Set (Phase T) :=
  {p | ∃ w : Orbit T, w.point (periodic hT) 0 = p ∧ ¬w.Clearance s}

/-- The cutoff is measurable and has the required Lipschitz scale. -/
theorem regularity (hT : T.FiniteHorizon) (c : TableConst) (hs : 0 < s) :
    Measurable (test hT c (scale c) s) ∧
    (∀ x, test hT c (scale c) s x ∈ Icc (0 : ℝ) 1) ∧
    ∀ x y, |test hT c (scale c) s x - test hT c (scale c) s y| ≤
      (width c)⁻¹ / s * dist x y := by
  have hp := mul_pos (positive c).2 hs
  have h := lip hp (project hT '' band T c (scale c*s))
  refine ⟨?_,fun x => (bounds hp x).1,?_⟩
  · suffices hh : LipschitzWith ⟨(width c*s)⁻¹,(inv_pos.mpr hp).le⟩ (test hT c (scale c) s) from
      hh.continuous.measurable
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact h x y
  intro x y
  rw [div_eq_mul_inv,← mul_inv]
  exact h x y

/-- Positive d. -/
theorem positive_D (c : TableConst) : 0 < D c (scale c) := by
  unfold D
  have := (positive c).1
  have := scale_pos c
  positivity

/-- Uniform linear bound on the section measure of the nonzero set. -/
theorem nonzero (hT : T.FiniteHorizon) (hc : T.IsConst c) (hf : c.sf = Section.offset T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioo (0:ℝ) 1,
      flat (periodic hT) {p | test hT c (scale c) s p ≠ 0} ≤ ENNReal.ofReal (C*s) := by
  obtain ⟨C,hC,h⟩ := flux hc (positive_D c)
  refine ⟨C,hC,?_⟩
  rintro s ⟨hs,hu⟩
  have hm : MeasurableSet {p | test hT c (scale c) s p ≠ 0} := ((regularity hT c hs).1 (measurableSet_singleton (0:ℝ))).compl
  rw [flat,Measure.map_apply (periodic hT).borel hm,← hf]
  apply h s hs _ ((periodic hT).borel hm)
  intro x hx hx'
  obtain ⟨j,z,hb,hh,_⟩ := support hT hx hs hu.le
    (show test hT c (scale c) s (project hT x) ≠ 0 from hx')
  exact ⟨j,z,hb,hh⟩

/-- The test integral and clearance measure use the same linear bound
up to the two possible section times. -/
theorem two_times (hT : T.FiniteHorizon) (hc : T.IsConst c) (hf : c.sf = Section.offset T)
    (hs : 0 < s) (hu : s < 1) :
    let f := test hT c (scale c) s
    let μ := flat (periodic hT)
    let E := {p | f p ≠ 0}
    (∫ p, f p ∂μ) ≤ μ.real E ∧ μ (small hT s) ≤ μ E + μ E := by
  intro f μ E
  have hm : Measurable f := (regularity hT c hs).1
  have hb : ∀ p, f p ∈ Icc (0 : ℝ) 1 := (regularity hT c hs).2.1
  have he : MeasurableSet E := (hm (measurableSet_singleton (0:ℝ))).compl
  have : IsFiniteMeasure μ := ⟨by rw [show μ univ = 1 from flat_one hT _]; simp⟩
  constructor
  · have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
        exact (hb x).2
    refine (integral_mono hi ((integrable_const (μ := μ) (1:ℝ)).indicator he) ?_).trans_eq ?_
    · intro x
      by_cases h : x ∈ E
      · rw [indicator_of_mem h]; exact (hb x).2
      rw [indicator_of_notMem h,show f x = 0 from not_not.mp h]
    rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
  have incl : small hT s ⊆ E ∪ previous hT ⁻¹' E := by
    rintro _ ⟨w,rfl,hw⟩
    rcases detects w hT hc hf hs hu hw with h|h
    · exact Or.inl (ne_of_eq_of_ne h one_ne_zero)
    right
    have heq := (return_orbit hT w (-1)).2
    rw [neg_add_cancel] at heq
    rw [mem_preimage,heq]
    exact ne_of_eq_of_ne h one_ne_zero
  refine (measure_mono incl).trans ((measure_union_le _ _).trans ?_)
  rw [show μ (previous hT ⁻¹' E) = μ E from flat_previous hT he]

/-- For Lemma 20.2. A common constant and the two clearance estimates. -/
structure Bounds (hT : T.FiniteHorizon) (C : ℝ) (f : ℝ → Phase T → ℝ) : Prop where
  positive : 0 < C
  measure : ∀ s : ℝ, 0 < s → flat (periodic hT) (small hT s) ≤ ENNReal.ofReal (C*s)
  range : ∀ s ∈ Ioo (0:ℝ) 1, ∀ p, f s p ∈ Icc (0 : ℝ) 1
  lipschitz : ∀ s ∈ Ioo (0:ℝ) 1, ∀ p q, |f s p - f s q| ≤ C / s * dist p q
  detects : ∀ s ∈ Ioo (0:ℝ) 1, ∀ w : Orbit T, ¬w.Clearance s →
    f s (w.point (periodic hT) 0) = 1 ∨ f s (previous hT (w.point (periodic hT) 0)) = 1
  integral : ∀ s ∈ Ioo (0:ℝ) 1, (∫ p, f s p ∂flat (periodic hT)) ≤ C*s

/-- Simultaneous bounds for a prescribed choice of table constants. -/
theorem size (hT : T.FiniteHorizon) (hc : T.IsConst c) (hf : c.sf = Section.offset T) :
    ∃ C : ℝ, Bounds hT C (test hT c (scale c)) := by
  obtain ⟨B,hB,h⟩ := nonzero hT hc hf
  let C := 1 + 2*B + (width c)⁻¹
  have hp := (positive c).2
  have h1 : 1 ≤ C := by unfold C; linarith [inv_pos.mpr hp]
  have hB' : 2*B ≤ C := by unfold C; linarith [inv_pos.mpr hp]
  refine ⟨C,by linarith,?_,fun _ hs => (regularity hT c hs.1).2.1,?_,?_,?_⟩
  · intro s hs
    by_cases hu : s < 1
    · refine (two_times hT hc hf hs hu).2.trans ((add_le_add (h s ⟨hs,hu⟩) (h s ⟨hs,hu⟩)).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    refine (measure_mono (subset_univ _)).trans ?_
    rw [flat_one hT,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le h1 (le_of_not_gt hu))
  · intro s hs p q
    refine ((regularity hT c hs.1).2.2 p q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hs.1.le) dist_nonneg)
    unfold C
    linarith
  · intro s hs w hw
    have he := (return_orbit hT w (-1)).2
    rw [neg_add_cancel] at he
    rw [he]
    exact detects w hT hc hf hs.1 hs.2 hw
  · intro s hs
    refine (two_times hT hc hf hs.1 hs.2).1.trans ?_
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h s hs)
    rw [ENNReal.toReal_ofReal (mul_nonneg hB.le hs.1.le)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) hs.1.le)

/-- For Lemma 20.2. Clearance and the Lipschitz cutoff. -/
theorem clearance (hT : T.FiniteHorizon) :
    ∃ (C : ℝ) (f : ℝ → Phase T → ℝ), Bounds hT C f := by
  obtain ⟨c,hc,hf⟩ := constants hT (Section.offset_pos hT) (Section.offset_separation hT)
  obtain ⟨C,h⟩ := size hT hc hf
  exact ⟨C,_,h⟩

end Cutoff
end Flows.Billiards3D.Section
