module

public import Flows.Framework.Criteria.UniformNonintegrabilityShrink
public import Flows.Framework.Criteria.CylinderMixing
public import Flows.Framework.Criteria.StripSizeTail

/-! # The displacement conditions from uniform nonintegrability -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework.IntervalBranches.Presents
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ} {width : List ι → ℝ} {L A κ δ : ℝ}
    {a b : ℕ → ι}
    [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
variable (h : D.Presents T u) (V : T.Realization) (W : V.recode.Realization)
    (hu : range u = D.I) (hd : D.Distortion L) (hl : 1 ≤ L)
    (hw : Diameters T u width) (ha : 0 < A) (hk : 0 < κ)
    (ht : ∀ s : ℝ, 0 < s → s ≤ 1 →
      T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal (A*s^κ))
    (hp : 0 < δ) (hg : ∀ t ∈ D.I, δ ≤ |D.gradient b t - D.gradient a t|)
include h hu hd hl hw ha hk ht hp hg

/-- Comparable displacement on the symbolic structure.
The upper constant absorbs the strip tail, and the lower constant
works for both the interval distortion and the stable product measure. -/
theorem comparable :
    ∃ lam η C c : ℝ, Cylinders.Comparable V.recode W.stableMeasure
      (fun x z => |u x-u z|) width lam κ η C c := by
  obtain ⟨lam,hl₀,hl₁,hs⟩ := h.shrink hu hd hl hw
  obtain ⟨η,hη,hsize⟩ := h.size V
  obtain ⟨c,hc,hlarge⟩ := h.large V W hp hg
  let C := max A (2*(D.K*(1-D.lam)⁻¹))
  have hL := zero_lt_one.trans_le hl
  refine ⟨lam,η,C,min L⁻¹ c,hw.unit,fun x z hn =>
    abs_pos.mpr (sub_ne_zero.mpr (h.injective.ne hn)),fun x => by simp,
    hw.diameter,hs,hl₀,hl₁,hk,hη,ha.trans_le (le_max_left _ _),lt_min (inv_pos.mpr hL) hc,
    ?_,?_,?_,?_⟩
  · intro w x z
    have hw₀ : 0 ≤ width w := (abs_nonneg _).trans ((hw.diameter w).1 ⟨x,z,rfl⟩)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left L⁻¹ c) hw₀)
      (abs_nonneg _)).trans (h.compare hd hL hw w x z).1
  · intro s hs hs'
    exact (ht s hs hs').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)))
  · intro x z y v
    exact (hsize x z y v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      (Real.rpow_nonneg dist_nonneg _))
  · intro x z
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      ((hlarge x z).trans (measure_mono ?_))
    intro p he
    exact (mul_le_mul_of_nonneg_right (min_le_right L⁻¹ c) (abs_nonneg (u x-u z))).trans
      (show c*|u x-u z| ≤ |displacement V.recode.B.shift x z p.1 p.2| from he)

/-- Remark 4.4 (Uniform nonintegrability). A derivative gap for one
pair of sequences suffices. The full future space is distinguished
and all visit weights are one. No exponential integral is needed
to obtain the displacement conditions. -/
theorem conditions :
    ∃ C c b₀ : ℝ, Boxes.Conditions V.recode.B V.recode.F V.recode.ν W.stableMeasure univ
      (Visits.fullFamily V.recode.F V.recode.mass) C c (κ/2) b₀ (1/8) 1 := by
  obtain ⟨_,η,_,_,g⟩ := h.comparable V W hu hd hl hw ha hk ht hp hg
  obtain ⟨_,_,hc,hs⟩ := g.star W.stable_mass
  exact ⟨_,_,_,W.conditions (Visits.fullFamily V.recode.F V.recode.mass)
    MeasurableSet.univ (by rw [V.recode.mass]; exact one_pos)
    g.holder (by norm_num) (by norm_num) one_pos hc (half_pos hk) hs⟩

/-- Mixing for the original realization.
The phase measure does not change on passing to symbolic pasts. -/
theorem mixing (he : T.ExponentialTail) (α β : ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ V.phaseMeasure ℝ α β P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ α β (4*P) d := by
  obtain ⟨W⟩ := V.recode.realize
  obtain ⟨_,_,_,_,g⟩ := h.comparable V W hu hd hl hw ha hk ht hp hg
  rw [← V.recode_phase W]
  exact g.mixing W (V.recode_tail.mpr he) α β hα hα' hβ hβ'

end
end Flows.Framework.IntervalBranches.Presents
