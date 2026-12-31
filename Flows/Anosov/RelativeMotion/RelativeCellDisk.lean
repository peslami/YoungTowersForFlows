module

public import Flows.Anosov.RelativeMotion.RelativeSRBDomination
public import Flows.Anosov.Passages.TransverseAtoms

/-! # Circuit increments on cells -/

@[expose] public section
open Set MeasureTheory Metric Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M}
    {U : Passage.Box A} {a b c d : ℝ}

omit [MeasurableSpace M] in
/-- Zero endpoint mass.
Apply the interval estimates to a singleton. -/
theorem singleton_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : IntervalBounds ν (labels U)) (ha : a ∈ labels U) :
    ν.real {a} = 0 := by
  have hi : (interior (labels U)).Nonempty := by
    exact ⟨0,mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds (0:ℝ) (show 0 < 2 * U.r by linarith [U.pos]))⟩
  have hm := no_atoms hν (isCompact_closedBall _ _)
    (convex_iff_ordConnected.mp (convex_closedBall _ _)) hi
  have h : ν.restrict (labels U) {a} = 0 := by
    exact le_antisymm (le_of_not_gt (fun hh => hm.not_isAtom _ (Measure.isAtom_singleton_iff.mpr hh))) bot_le
  rw [Measure.restrict_apply (measurableSet_singleton _),inter_eq_self_of_subset_left
    (singleton_subset_iff.mpr ha)] at h
  simp [Measure.real,h]

/-- Closed and half-open cells.
Use the density bounds to remove the boundary. -/
theorem cell_ae (B : MeasuredBox μ U)
    (hab : a ≤ b) (hcd : c ≤ d) (hi : Icc a b ⊆ labels U) (hj : Icc c d ⊆ labels U) :
    (Icc a b ×ˢ Icc c d) =ᵐ[B.m] (Ioc a b ×ˢ Ioc c d) := by
  let := B.first
  let := B.second
  let := B.finite
  have ha := hi (left_mem_Icc.mpr hab)
  have hc := hj (left_mem_Icc.mpr hcd)
  have h₁ : B.m ({a} ×ˢ Icc c d) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    have hh := (B.density.rectangle (singleton_subset_iff.mpr ha) hj
      (measurableSet_singleton _) measurableSet_Icc).2
    rw [singleton_zero B.horizontal ha,zero_mul,mul_zero] at hh
    exact le_antisymm hh measureReal_nonneg
  have h₂ : B.m (Icc a b ×ˢ {c}) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    have hh := (B.density.rectangle hi (singleton_subset_iff.mpr hc)
      measurableSet_Icc (measurableSet_singleton _)).2
    rw [singleton_zero B.vertical hc,mul_zero,mul_zero] at hh
    exact le_antisymm hh measureReal_nonneg
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₁,measure_eq_zero_iff_ae_notMem.mp h₂] with p h₁ h₂
  simp only [mem_prod,mem_singleton_iff,mem_Icc,mem_Ioc] at h₁ h₂ ⊢
  grind

omit [MeasurableSpace M] in
/-- Circuit increment.
Take the mixed difference of the circuit based at the origin. -/
theorem circuit_increment (ha : a ∈ labels U) (hb : b ∈ labels U)
    (hc : c ∈ labels U) (hd : d ∈ labels U) :
    let F := fun p : ℝ × ℝ => (A.coefficients U.b).time 0 p.1 0 p.2
    F (b,d) - F (a,d) - (F (b,c) - F (a,c)) = (A.coefficients U.b).time a b c d := by
  intro F
  have h₀ : (0:ℝ) ∈ labels U := inner_labels U (mem_ball_self U.pos)
  have h := sides U
  have hx (y) (hy : y ∈ labels U) : F (b,y) - F (a,y) = (A.coefficients U.b).time a b 0 y := by
    exact sub_eq_of_eq_add' (Circulation.Form.split_x _ _ _ _ _ a
      (h.horizontal _ h₀ _ ha _ h₀) (h.horizontal _ ha _ hb _ h₀)
      (h.horizontal _ h₀ _ ha _ hy) (h.horizontal _ ha _ hb _ hy))
  rw [hx d hd,hx c hc]
  exact sub_eq_of_eq_add' (Circulation.Form.split_y _ _ _ _ _ c
    (h.vertical _ ha _ h₀ _ hc) (h.vertical _ ha _ hc _ hd)
    (h.vertical _ hb _ h₀ _ hc) (h.vertical _ hb _ hc _ hd))

end Flows.Anosov.Relative
