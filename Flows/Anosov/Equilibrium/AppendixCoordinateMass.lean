module

public import Flows.Anosov.Equilibrium.AppendixRelativeMass
public import Flows.Anosov.Visits.TransverseLengthComparison

/-! # Interval powers for plaque measures in transverse coordinates -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}
variable {φ : M → ℝ} {α K P δ τ : ℝ} {C : Set (LeafDistance A ℝ a)}
    {c B : ℝ≥0∞}
variable {I : Set ℝ} {ν : Measure ℝ} {p : ℝ → ℝ} {l L : ℝ}

/-- Arclength parametrization of labels.
Lengths of differences of arclength coordinates are comparable to label distances. -/
structure LabelArc (p : ℝ → ℝ) (I : Set ℝ) (l L : ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  interval : OrdConnected I
  compact : IsCompact I
  bounds : ∀ x ∈ I, ∀ y ∈ I,
    l * dist x y ≤ dist (p x) (p y) ∧ dist (p x) (p y) ≤ L * dist x y

/-- Images of closed intervals.
The label map is continuous on the full interval, including both endpoints. -/
theorem LabelArc.image (h : LabelArc p I l L) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) :
    IsCompact (p '' Icc x y) ∧ uIcc (p x) (p y) ⊆ p '' Icc x y := by
  have hl : LipschitzOnWith ⟨L,h.upper.le⟩ p I :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => (h.bounds x hx y hy).2
  have hc := hl.continuousOn.mono (h.interval.out hx hy)
  refine ⟨isCompact_Icc.image_of_continuousOn hc,?_⟩
  rw [← uIcc_of_le hxy] at hc ⊢
  exact intermediate_value_uIcc hc

/-- A centered subinterval in arclength.
For the midpoint of the smaller image the same center controls the larger image. -/
theorem LabelArc.center (h : LabelArc p I l L) {x y u v : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x < y) (hu : x ≤ u) (hv : v ≤ y) (hs : (y-x)/8 ≤ v-u) :
    ∃ z : ℝ, ball z (l/(16*L)*(L*(y-x))) ⊆ p '' Icc u v ∧
      p '' Icc x y ⊆ closedBall z (L*(y-x)) := by
  have huv : u < v := by linarith
  have hi := h.interval.out hx hy
  have hu' := hi (show u ∈ Icc x y from ⟨hu,huv.le.trans hv⟩)
  have hv' := hi (show v ∈ Icc x y from ⟨hu.trans huv.le,hv⟩)
  let z := (p u + p v)/2
  have hl := (h.bounds u hu' v hv').1
  rw [dist_comm u v,Real.dist_eq,abs_of_pos (sub_pos.mpr huv),Real.dist_eq] at hl
  have hL := h.upper
  have hr : l/(16*L)*(L*(y-x)) = l*(y-x)/16 := by field_simp
  have hb : ball z (l/(16*L)*(L*(y-x))) ⊆ p '' Icc u v := by
    refine Subset.trans ?_ (h.image hu' hv' huv.le).2
    intro w hw
    rw [mem_ball,Real.dist_eq,abs_lt,hr] at hw
    have hf := mul_le_mul_of_nonneg_left hs h.lower.le
    unfold z at hw
    rcases le_total (p u) (p v) with h₁|h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at hl
      rw [uIcc_of_le h₁]
      constructor <;> linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hl
    rw [uIcc_of_ge h₁]
    constructor <;> linarith
  have hp : 0 < l/(16*L)*(L*(y-x)) := by rw [hr]; exact div_pos (mul_pos h.lower (sub_pos.mpr hxy)) (by norm_num)
  obtain ⟨a,ha,he⟩ := hb (mem_ball_self hp)
  have ha' : a ∈ Icc x y := Icc_subset_Icc hu hv ha
  refine ⟨z,hb,?_⟩
  rintro _ ⟨b,hb',rfl⟩
  rw [mem_closedBall,← he]
  refine (h.bounds _ (hi hb') _ (hi ha')).2.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]

end Flows.Anosov.Flow.LeafDistance
