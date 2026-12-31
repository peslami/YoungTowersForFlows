module

public import Flows.Anosov.Scales.ScalesOrdinaryDirection

/-! # Stable length from a transverse strip -/

@[expose] public section
open Set Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M}
    {P : Parameters A} {U : Passage.Box A} {d : ℝ}

/-- One disk.
Use positive horizontal mass above a prescribed width. -/
theorem stable_bound (B : MeasuredBox μ U) (h : LengthBounds B.σ (labels U)) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q u v : ℝ,
      d ≤ q-p → u < v → Icc p q ⊆ ball (0:ℝ) U.r → Icc u v ⊆ ball (0:ℝ) U.r →
      v-u ≤ C * B.m.real (Icc p q ×ˢ Icc u v) := by
  let := B.first
  let := B.second
  have hn : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨c,_,hc,_,g⟩ := vertical_comparison B.density h B.horizontal
    (isCompact_closedBall _ _) (outer_origin U).first hn hd
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro p q u v hpq huv hQ hE
  have hi : ball (0:ℝ) U.r ⊆ labels U :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))
  have hl := (g _ (hQ.trans hi) measurableSet_Icc p q Ioo_subset_Icc_self hpq
    _ (hE.trans hi) ordConnected_Icc measurableSet_Icc).1
  rw [Real.volume_real_Icc_of_le huv.le] at hl
  exact (le_inv_mul_iff₀ hc).mpr hl

/-- Finite atlas.
Take a common bound over the disks. -/
theorem stable_bound_atlas (B : ∀ U, U ∈ P.s → MeasuredBox μ U)
    (h : ∀ U, ∀ hU : U ∈ P.s, LengthBounds (B U hU).σ (labels U)) :
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ U, ∀ hU : U ∈ P.s, ∀ p q u v : ℝ,
      d ≤ q-p → u < v → Icc p q ⊆ ball (0:ℝ) U.r → Icc u v ⊆ ball (0:ℝ) U.r →
      v-u ≤ C * (B U hU).m.real (Icc p q ×ˢ Icc u v) := by
  classical
  intro d hd
  choose c hc g using fun i : P.s => stable_bound (B i.val i.property) (h i.val i.property) hd
  obtain ⟨W,hW⟩ := P.nonempty
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ c
    ⟨⟨W,hW⟩,Finset.mem_univ _⟩
  refine ⟨c i,hc i,?_⟩
  intro U hU p q u v hpq huv hQ hE
  exact (g ⟨U,hU⟩ p q u v hpq huv hQ hE).trans
    (mul_le_mul_of_nonneg_right (hi ⟨U,hU⟩ (Finset.mem_univ _)) measureReal_nonneg)

end Flows.Anosov.Equilibrium
