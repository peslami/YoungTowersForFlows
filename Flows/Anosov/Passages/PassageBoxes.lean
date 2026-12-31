module

public import Flows.Anosov.Passages.PassageObservation
public import Flows.Anosov.Geometry.HeightsAtlas

/-! # Shrink the boxes for short lifts -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage
open Flow Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M}

/-- Box with short strong lifts.
Use nested boxes with uniform bounds on strong sides over the larger disk. -/
structure Box (A : Flow M) extends Window A where
  size : r ≤ 1
  short : ∀ u ∈ closedBall (0:ℝ × ℝ) (2*r), ∀ v ∈ closedBall (0:ℝ × ℝ) (2*r),
    Plante.ShortLift A b u v 0 ∧ |A.advance b u v 0| < 1

section
open Box

/-- Shrinking at a point.
Restrict the radius without changing the reference coordinates. -/
theorem Box.around (A : Flow M) (p : M) : ∃ W : Box A, p ∈ W.core ∧ W.b p = 0 := by
  obtain ⟨W,hp,hz⟩ := Window.around A p
  have h₀ : (0:Coordinates) ∈ W.b.target := hz ▸ W.b.map_source hp.1
  obtain ⟨N⟩ := neighborhood W.adapted h₀ zero_lt_one
  let r := min W.r (N.ρ/4)
  have hm : r ≤ W.r := min_le_left _ _
  have hr : r ≤ N.ρ/4 := min_le_right _ _
  have hs : 2*r ≤ 2*W.r := by linarith
  have ht : 2*r < N.ρ := by linarith [N.radius]
  have h : 0 < r := lt_min W.pos (by have := N.radius; positivity)
  let V : Window A := ⟨W.b,W.adapted,r,h,(closedBall_subset_closedBall hs).trans W.outer,
    fun z hz => W.sides z (closedBall_subset_closedBall hs hz)⟩
  have hl : V.r ≤ 1 := by change r ≤ 1; linarith [N.size]
  refine ⟨⟨V,hl,?_⟩,⟨hp.1,?_⟩,hz⟩
  · intro u hu v hv
    obtain ⟨h₁,h₂⟩ := N.lifts u (closedBall_subset_ball ht hu) v (closedBall_subset_ball ht hv)
    exact ⟨h₁,lt_of_lt_of_le h₂ (by linarith [N.short])⟩
  change W.b p ∈ ball 0 r
  rw [hz]
  exact mem_ball_self h

/-- Finite atlas with short strong lifts.
Use compactness after shrinking the centered boxes. -/
theorem Box.atlas (A : Flow M) :
    ∃ s : Finset (Box A), (∀ p : M, ∃ W ∈ s, p ∈ W.core) ∧
      ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ W ∈ s,
        ∀ u ∈ W.heights.I ×ˢ W.heights.J, ∀ v ∈ W.heights.I ×ˢ W.heights.J,
          |W.heights.D u.1 u.2 - W.heights.D v.1 v.2| ≤ K * dist u v ^ α := by
  let := A.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun W : Box A => W.core)
    (fun W => W.open_core) (fun p _ => by
      obtain ⟨W,hp,_⟩ := around A p
      exact mem_iUnion.mpr ⟨W,hp⟩)
  obtain ⟨α,K,ha,hK,h⟩ := uniform A (b := fun W : s => W.val.b) (fun W => W.val.heights)
    (fun W _ hz => W.val.disk_target hz)
  refine ⟨s,?_,α,K,ha,hK,fun W hW => h ⟨W,hW⟩⟩
  intro p
  obtain ⟨W,hW,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨W,hW,hp⟩

end
end Flows.Anosov.Passage
