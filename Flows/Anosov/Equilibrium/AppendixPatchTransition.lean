module

public import Flows.Anosov.Equilibrium.AppendixOpenPatch

/-! # The full overlap formula at a common point -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}



/-- Change of box coordinates.
Translate the time at fixed labels and apply the two label changes. -/
def BoxOverlap.change (B : BoxOverlap U V) (b : ℝ × ℝ → ℝ) (z : Coordinates) : Coordinates :=
  ((B.X.f z.1.1,B.Y.f z.1.2),z.2+b z.1)

/-- Transition on a neighborhood.
Use a single fixed projection time for the two label changes. The vertical derivative
of the flight gives the height at every nearby time. -/
theorem patch_transition {q : M} (hu : q ∈ patch U) (hv : q ∈ patch V) :
    ∃ (B : BoxOverlap U V) (b : ℝ × ℝ → ℝ), ∀ᶠ w in 𝓝 q,
      (U.b w).1 ∈ B.X.I ×ˢ B.Y.I ∧ V.b w = B.change b (U.b w) := by
  obtain ⟨r,H⟩ := patch_projection hu hv
  obtain ⟨B,hx,hy,hf,hg,h₁,h₂⟩ := H.rectangle
  let T := (U.b q).2
  let p := (U.b q).1
  let b := fun z : ℝ × ℝ => projected_height U V T z.1 z.2 - T
  refine ⟨B,b,?_⟩
  have hc := U.b.continuousAt hu.1
  have he : ∀ᶠ w in 𝓝 q, (U.b w).1 ∈ B.X.I ×ˢ B.Y.I :=
    hc.fst (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy))
  have ht : ∀ᶠ w in 𝓝 q, ((U.b w).1,(U.b w).2-T) ∈ ball (p,0) r := by
    have hd := hc.fst.prodMk (hc.snd.sub (continuousAt_const (y := T)))
    exact hd (by simpa only [p,T,Pi.sub_apply,sub_self] using ball_mem_nhds (p,(0:ℝ)) H.pos)
  filter_upwards [he,ht,U.b.open_source.eventually_mem hu.1] with w hw hh hu'
  refine ⟨hw,?_⟩
  let u := ((U.b w).1,(U.b w).2-T)
  let v := ((U.b w).1,(0:ℝ))
  have hh' : v ∈ ball (p,0) r := at_zero (p := p) (h₁ hw.1) (h₂ hw.2)
  have hd : Passage.flight A U.b V.b T u = V.b w := by
    have h : A.act T (U.b.symm u) = w := by
      rw [U.adapted.2.2.2.1 _ _ (H.flight hh).1,A.add,
        show T+u.2 = (U.b w).2 by simp [u]]
      exact (U.adapted.2.2.2.1 _ _ (U.b.map_source hu')).symm.trans (U.b.left_inv hu')
    exact congrArg V.b h
  rw [← hd,BoxOverlap.change,hf,hg]
  refine Prod.ext (H.flight.read hh) ?_
  have k := Passage.height_change U.adapted V.adapted (convex_ball _ _) H.flight hh hh' rfl
  change (U.b w).2 - T - (Passage.flight A U.b V.b T u).2 =
    0 - projected_height U V T (U.b w).1.1 (U.b w).1.2 at k
  change (Passage.flight A U.b V.b T u).2 = (U.b w).2 + b (U.b w).1
  unfold b
  linarith

end Flows.Anosov.Equilibrium
