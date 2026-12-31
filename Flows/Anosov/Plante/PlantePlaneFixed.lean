module

public import Flows.Anosov.Plante.PlantePlaneLines

/-! # Absence of nonzero fixed periods -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
variable (D : G.Development)

/-- Uniform separation of translates.
A translation outside the period group gives a positive distance on a compact quotient. -/
theorem separated {v : E} (hv : v ∉ D.periods) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ dist (D.π x) (D.π (x+v)) := by
  let f := fun x => dist (D.π x) (D.π (x+v))
  have hc : Continuous f := D.cont.dist (D.cont.comp (continuous_id.add continuous_const))
  have hk := D.compact_image hc (by
    intro w hw x
    unfold f
    rw [show x+w+v = x+v+w by abel]
    exact congrArg₂ dist (hw x) (hw (x+v)))
  obtain ⟨_,⟨x,rfl⟩,hh⟩ := hk.exists_isMinOn (range_nonempty f) continuousOn_id
  refine ⟨f x,dist_pos.mpr ?_,fun y => hh (mem_range_self y)⟩
  intro h
  have he := D.fiber.mp h.symm
  rw [add_sub_cancel_left] at he
  exact hv he

section
open Lift
variable {D} (L : D.Lift)

/-- Iteration of the lift.
Compose the projection identity at consecutive iterates. -/
theorem Lift.iterate (x : E) (k : ℕ) :
    D.π (L.H^[k] x) = G.moveInt ↑(k * L.n) (D.π x) := by
  induction k with
  | zero => simp [moveInt_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply',L.over,ih,moveInt_add,Nat.succ_mul,
      Nat.cast_add,add_comm]

/-- Vertical part of a fixed period.
Use preservation of the coordinate lines and equivariance. -/
theorem Lift.vertical (v : D.periods) (hv : L.action v = v) (x : E) :
    L.H (x+(0,v.val.2)) = L.H x + (0,v.val.2) := by
  have h₁ := L.axis .stable (u := x+(0,v.val.2)) (v := x) (by simp [Axis.label])
  have h₂ := L.axis .unstable (u := x+(0,v.val.2)) (v := x+v.val) rfl
  rw [L.translate,hv] at h₂
  exact Prod.ext (by simpa [Axis.label] using h₁) h₂

/-- Triviality of fixed periods.
Vertical contraction contradicts uniform separation unless the vertical part is a period. -/
theorem Lift.fixed (v : D.periods) (hv : L.action v = v) : v = 0 := by
  let w : E := (0,v.val.2)
  have h₁ : w ∈ D.periods := by
    by_contra hn
    obtain ⟨ε,hε,hs⟩ := D.separated hn
    have he (k : ℕ) : L.H^[k] w = L.H^[k] 0 + w := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
        exact L.vertical v hv _
    have ha := D.approaches .stable (u := 0) (v := w) rfl
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ha ε hε)
    have hh := hN (N * L.n) (Nat.le_mul_of_pos_right N L.positive)
    simp only [Axis.step,← L.iterate,he] at hh
    exact (hs _).not_gt hh
  have hz : w = 0 := D.no_axis (a := .stable) h₁ rfl
  exact Subtype.ext (D.no_axis (a := .unstable) v.property (congrArg Prod.snd hz))

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
