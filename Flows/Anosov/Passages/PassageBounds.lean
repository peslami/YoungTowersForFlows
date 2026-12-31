module

public import Flows.Anosov.Passages.PassageRectangle
public import Flows.Anosov.Passages.PassageDensity

/-! # Bounds for transverse densities -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {p : M} {V : Volume M} {z : Coordinates}

/-- Positive continuous density.
Use nonvanishing of the volume on a frame and continuity on the chart. -/
theorem Reference.chart (h : Reference A V) (hb : A.Adapted b) (hz : z ∈ b.target) :
    0 < chartDensity V b z ∧ ContinuousAt (chartDensity V b) z := by
  let := A.smooth
  refine ⟨abs_pos.mpr (h.nonzero _ _ (frame_independent hb hz)),?_⟩
  refine (h.continuous b.symm (fun i z => frame b z i) z (b.symm.continuousAt hz) ?_).abs
  intro i
  let e : Coordinates := ![(0,1),((1,0),0),((0,1),0)] i
  let f : Coordinates × Coordinates → TangentBundle Iᶜ Coordinates :=
    (tangentBundleModelSpaceHomeomorph Iᶜ).symm
  have hf : Continuous f := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
  have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (f (z,e)) :=
    (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hz)).continuousAt_tangentMap (by decide)
  exact (ht.comp hf.continuousAt).comp (f := fun z : Coordinates => (z,e))
    (continuous_id.prodMk (continuous_const (y := e))).continuousAt

/-- Uniform bounds on a closed box.
Take positive extrema on a compact coordinate ball. -/
theorem Reference.bounds (h : Reference A V) (W : Box A) :
    ∃ m K : ℝ, 0 < m ∧ ∀ p : M, ∀ hp : p ∈ W.outerBox,
      density V W.adapted hp.1 ∈ Icc m K := by
  let S := closedBall (0:Coordinates) (2*W.r)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hn : S.Nonempty := ⟨0,mem_closedBall_self (by linarith [W.pos])⟩
  have hc : ContinuousOn (chartDensity V W.b) S := fun z hz =>
    (h.chart W.adapted (W.outer hz)).2.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn hc
  obtain ⟨y,_,hK⟩ := hs.exists_isMaxOn hn hc
  refine ⟨_,chartDensity V W.b y,(h.chart W.adapted (W.outer hx)).1,?_⟩
  intro p hp
  rw [density_eq]
  exact ⟨hm hp.2,hK hp.2⟩

end Flows.Anosov.Passage
