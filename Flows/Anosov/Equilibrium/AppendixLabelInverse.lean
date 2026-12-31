module

public import Flows.Anosov.Equilibrium.AppendixLabelDerivative

/-! # Inverse transverse coordinates on a complete unstable line -/

@[expose] public section
open Set Filter Real Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A} {p H : ℝ → ℝ}

/-- Reading a shifted disk locally.
Freeze the correcting height at the point where the derivative will be taken. -/
theorem read_shift (hH : ContinuousOn H (labels U))
    (hg : ∀ y ∈ labels U, D.point (p y) = A.act (H y) (disk U.b (y,0)))
    {x : ℝ} (hx : x ∈ interior (labels U)) :
    A.act (-H x) (D.point (p x)) ∈ U.outerBox ∧
    ∀ᶠ y in 𝓝 x, (U.b (A.act (-H x) (D.point (p y)))).1.1 = y := by
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  have hu := labels_target U (x,0) ⟨interior_subset hx,hz⟩
  have h₀ := mem_interior_iff_mem_nhds.mp hx
  have ht : ContinuousAt (fun y : ℝ => ((y,(0:ℝ)),-H x + H y)) x :=
    (continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds
      (continuousAt_const.add (hH.continuousAt h₀))
  refine ⟨?_,?_⟩
  · rw [hg _ (interior_subset hx),A.add,neg_add_cancel,A.zero]
    refine ⟨U.b.map_target hu,?_⟩
    change U.b (U.b.symm ((x,0),0)) ∈ closedBall 0 (2*U.r)
    rw [U.b.right_inv hu,mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le (max_le (interior_subset hx) hz) hz
  have hi : ((x,(0:ℝ)),-H x + H x) ∈ U.b.target := by rwa [neg_add_cancel]
  filter_upwards [h₀,ht (U.b.open_target.mem_nhds hi)] with y hy hy'
  change ((y,(0:ℝ)),-H x + H y) ∈ U.b.target at hy'
  rw [hg _ hy,A.add,disk,← U.adapted.2.2.2.1 _ _ hy',U.b.right_inv hy']

/-- Derivative bounds in the inverse direction.
Only the interior of the label interval is needed. -/
theorem UnitLine.inverse_bounds (h : D.UnitLine) (hp : ContinuousOn p (labels U))
    (hH : ContinuousOn H (labels U)) (hb : ∀ x ∈ labels U, |H x| ≤ 2)
    (hg : ∀ y ∈ labels U, D.point (p y) = A.act (H y) (disk U.b (y,0))) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ x ∈ interior (labels U), DifferentiableAt ℝ p x ∧
      l ≤ |deriv p x| ∧ |deriv p x| ≤ L := by
  obtain ⟨c,C,hc,hC,g⟩ := h.read U
  refine ⟨C⁻¹,c⁻¹,inv_pos.mpr hC,inv_pos.mpr hc,?_⟩
  intro x hx
  obtain ⟨hu,he⟩ := read_shift hH hg hx
  obtain ⟨v,hd,hl,hr⟩ := g (-H x) (by rw [abs_neg]; exact hb _ (interior_subset hx)) _ hu
  have hv := hc.trans_le hl
  have hi := HasDerivAt.of_local_left_inverse (hp.continuousAt (mem_interior_iff_mem_nhds.mp hx))
    hd (abs_pos.mp hv) he
  rw [hi.deriv,abs_inv]
  exact ⟨hi.differentiableAt,inv_anti₀ hv hr,
    inv_anti₀ hc hl⟩

end Flows.Anosov.Flow.LeafDistance
