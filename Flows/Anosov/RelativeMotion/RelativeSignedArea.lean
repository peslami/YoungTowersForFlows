module

public import Flows.Anosov.Passages.PassageBounds
public import Mathlib.Basic.Real.Sign

/-! # Orientation of a transverse disk -/

@[expose] public section
open Set Filter Manifold Metric Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {b c : Flow.Chart M} {p : M} {z : Coordinates}

/-- Oriented area.
Evaluate the volume using the generator as first vector. -/
def oriented (V : Volume M) (b : Chart M) (z : Coordinates) :=
  V (b.symm z) (frame b z)

/-- Disk sign.
Take the orientation sign at the center. -/
def diskSign (V : Volume M) (U : Box A) : ℝ :=
  Real.sign (oriented V U.b 0)

/-- Evaluation on the coordinate axes.
Replace the time direction by the generator. -/
theorem oriented_eq (V : Volume M) (hb : A.Adapted b) (hp : p ∈ b.source) :
    oriented V b (b p) = V p ![A.X p,axis hb hp (1,0),axis hb hp (0,1)] := by
  suffices ∀ z ∈ b.target, ∀ h : b.symm z ∈ b.source,
      oriented V b z = V (b.symm z)
        ![A.X (b.symm z),axis hb h (1,0),axis hb h (0,1)] by
    have h := this (b p) (b.map_source hp)
    rw [b.left_inv hp] at h
    exact h hp
  intro z hz h
  unfold oriented
  apply congrArg (V (b.symm z))
  funext i
  apply hb.injective h
  have hh (j) : chartVector b (b.symm z) (frame b z j) =
      ![(0,1),((1,0),0),((0,1),0)] j := hb.right hz _
  rw [hh]
  fin_cases i
  · exact (generator hb h).symm
  · exact (axis_eq hb h _).symm
  · exact (axis_eq hb h _).symm

/-- Continuity.
Use the continuous reference volume and smooth chart. -/
theorem oriented_continuous (h : Reference A V) (hb : A.Adapted b) :
    ContinuousOn (oriented V b) b.target := by
  let := A.smooth
  intro z hz
  refine ContinuousAt.continuousWithinAt
    (h.continuous b.symm (fun i z => frame b z i) z (b.symm.continuousAt hz) ?_)
  intro i
  let e : Coordinates := ![(0,1),((1,0),0),((0,1),0)] i
  let f : Coordinates × Coordinates → TangentBundle Iᶜ Coordinates :=
    (tangentBundleModelSpaceHomeomorph Iᶜ).symm
  have hf : Continuous f := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
  have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (f (z,e)) :=
    (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hz)).continuousAt_tangentMap (by decide)
  exact (ht.comp hf.continuousAt).comp (f := fun z : Coordinates => (z,e))
    (continuous_id.prodMk (continuous_const (y := e))).continuousAt

/-- Sign on the whole disk.
Use connectedness and nonvanishing. -/
theorem diskSign_eq (h : Reference A V) (U : Box A)
    (hz : z ∈ closedBall (0:Coordinates) (2*U.r)) :
    diskSign V U = Real.sign (oriented V U.b z) := by
  have hs := (convex_closedBall (0:Coordinates) (2*U.r)).isPreconnected
  have hc := (oriented_continuous h U.adapted).mono U.outer
  have h₀ : (0:Coordinates) ∈ closedBall 0 (2*U.r) :=
    mem_closedBall_self (by linarith [U.pos])
  have hn (w) (hw : w ∈ closedBall (0:Coordinates) (2*U.r)) : oriented V U.b w ≠ 0 :=
    h.nonzero _ _ (frame_independent U.adapted (U.outer hw))
  unfold diskSign
  rcases (hn _ h₀).lt_or_gt with ha|ha <;> rcases (hn _ hz).lt_or_gt with hb|hb
  · rw [Real.sign_of_neg ha,Real.sign_of_neg hb]
  · obtain ⟨w,hw,he⟩ := hs.intermediate_value h₀ hz hc (show (0:ℝ) ∈ _ from ⟨ha.le,hb.le⟩)
    exact (hn w hw he).elim
  · obtain ⟨w,hw,he⟩ := hs.intermediate_value hz h₀ hc (show (0:ℝ) ∈ _ from ⟨hb.le,ha.le⟩)
    exact (hn w hw he).elim
  rw [Real.sign_of_pos ha,Real.sign_of_pos hb]

end Flows.Anosov.Relative
