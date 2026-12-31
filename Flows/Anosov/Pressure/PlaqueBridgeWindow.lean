module

public import Flows.Anosov.Pressure.PlaqueBridge

/-! # Uniform integral comparison at matching horizontal labels -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}
open Flows.Anosov.Equilibrium

/-- Bounded cost under a bounded shift.
The distortion on the stable arc is integrable in forward time.
The time shift adds at most two endpoint contributions. -/
theorem tracking_cost {x y : M} {R L : ℝ}
    (h : A.Tracks x y s a R) (ha : 0 < a) (hR : 0 ≤ R)
    (hf : HolderControl φ α K) (hα : 0 < α) (hs : |s| ≤ L) (ht : 0 ≤ t) :
    |total A φ t x - total A φ t y| ≤ 2*K*L+K/(a*α)*R^α := by
  have h' : A.Tracks (A.act s x) y 0 a R := by
    intro u hu
    rw [add_zero,A.add]
    exact h u hu
  have hi := A.total_distortion h' hf hα ha hR ht
  have hj := Visits.shift_bound A (hf.continuous hα) (B := K)
    (fun x => by simpa using hf.bound x) s t x
  rw [abs_sub_comm] at hj
  refine (abs_sub_le _ (total A φ t (A.act s x)) _).trans (add_le_add ?_ hi)
  exact hj.trans (by linarith only [mul_le_mul_of_nonneg_left hs hf.nonneg])

/-- A neighborhood with bounded cost.
Select a single point on the line. The same selection works for all
later times and the integral comparison holds from time zero. -/
theorem weighted_window (A : Flow M) (z : M) (hf : HolderControl φ α K)
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ (V : Set M) (T B : ℝ), IsOpen V ∧ z ∈ V ∧
      ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
        ∀ p, D.point p ∈ V → ∀ y ∈ V, ∃ x : ℝ, dist p x < 1 ∧
          (∀ t ≥ T, dist (A.act t (D.point x)) (A.act t y) < ε) ∧
          ∀ t ≥ 0, |total A φ t (D.point x) - total A φ t y| ≤ B := by
  obtain ⟨U,hz,he⟩ := Passage.Box.around A z
  obtain ⟨L,_,W,ho,hw,hs,hj,ht⟩ := near_projection_heights hz he (half_pos hε)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  obtain ⟨V,hV,hz',hW,h⟩ := label_window hz one_pos ho hw hs
  obtain ⟨b,R,hb,hR,hb'⟩ := projection_tracks U
  let B := 2*K*(ε/2/2/L)+K/(b*α)*R^α
  refine ⟨V,T,B+B,hV,hz',?_⟩
  intro a D hD p hp y hy
  obtain ⟨x,hx,hi,hx'⟩ := h D hD p hp y hy
  refine ⟨x,hx,?_,?_⟩
  · intro t ht'
    have hu := hT t ht' _ hi
    rw [hx'] at hu
    exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add hu
      (hT t ht' _ (hW hy))).trans_eq (add_halves ε))
  intro t ht'
  have hu (w) (hw : w ∈ W) := tracking_cost (hb' w (hs hw) (hj w hw).1.le)
    hb hR hf hα (hj w hw).2.le ht'
  have hc := hu _ hi
  rw [hx',abs_sub_comm] at hc
  exact (abs_sub_le _ _ _).trans (add_le_add hc (hu _ (hW hy)))

/-- Uniform comparison for sufficiently close points.
Choose a Lebesgue number of the finite cover and the two largest costs. -/
theorem weighted_projection (A : Flow M) (hf : HolderControl φ α K)
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ ρ T B : ℝ, 0 < ρ ∧ ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine →
      ∀ (p : ℝ) (y : M), dist (D.point p) y < ρ → ∃ x : ℝ, dist p x < 1 ∧
        (∀ t ≥ T, dist (A.act t (D.point x)) (A.act t y) < ε) ∧
        ∀ t ≥ 0, |total A φ t (D.point x) - total A φ t y| ≤ B := by
  classical
  let _ := A.compact
  let _ := A.connected
  choose V T B ho hz hh using fun z => weighted_window A z hf hα hε
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x,hz x⟩)
  have hcov : univ ⊆ ⋃ p : s, V p.val := by
    intro x hx
    obtain ⟨p,hp,hy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hy⟩
  obtain ⟨ρ,hρ,hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun p : s => ho p.val) hcov
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  obtain ⟨u,hu,_⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image s T ⟨u,hu⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image s B ⟨u,hu⟩
  refine ⟨ρ,T v,B w,hρ,?_⟩
  intro a D hD p y hy
  obtain ⟨i,hi⟩ := hb y (mem_univ _)
  obtain ⟨x,hx,ht,hc⟩ := hh i.val D hD p (hi hy) y (hi (mem_ball_self hρ))
  exact ⟨x,hx,fun t h => ht t ((hv _ i.property).trans h),
    fun t h => (hc t h).trans (hw _ i.property)⟩

end Flows.Anosov.Flow.LeafDistance
