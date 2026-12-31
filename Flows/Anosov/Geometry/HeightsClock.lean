module

public import Flows.Anosov.Geometry.HeightsChart
public import Flows.Anosov.Geometry.HeightsNear
public import Flows.Anosov.Geometry.BoxFlowBox

/-! # Local time as a chart coordinate -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {b : Chart M}

/-- Time coordinate.
Read the final component in an adapted chart. -/
def time (b : Chart M) (q : M) := (b q).2

set_option backward.isDefEq.respectTransparency false in
/-- Bound on time variation.
Apply the local metric comparison to the time coordinate. -/
theorem time_bound (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : M × M in 𝓝 (p,p),
      dist (time b y.1) (time b y.2) ≤ C * dist y.1 y.2 := by
  let := A.smooth
  have hu : ∀ᶠ y in 𝓝 p, ContMDiffAt I₃ I₁ 1 (time b) y := by
    filter_upwards [b.open_source.mem_nhds hp] with y hy
    have h : ContMDiff 𝓘(ℝ,Coordinates) I₁ 1 Prod.snd :=
      contMDiff_iff_contDiff.mpr contDiff_snd
    exact (h _).comp y (hb.2.1.contMDiffAt (b.open_source.mem_nhds hy))
  let f := fun w : TangentBundle I₃ M => ‖mfderiv I₃ I₁ (time b) w.1 w.2‖
  have hc : ContinuousAt f ⟨p,0⟩ := by
    have h := hu.self_of_nhds.continuousAt_tangentMap (by decide) (x₀ := ⟨p,0⟩)
    simp only [f,norm_tangentSpace_vectorSpace]
    exact ((tangentBundleModelSpaceHomeomorph I₁).continuous.continuousAt.comp h).snd.norm
  obtain ⟨K,hK,h⟩ := scale A p f
    (by intro y; simp [f]) (by
      intro y s hs v
      simp only [f,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs]) hc
  exact ⟨2*K,by positivity,near A hK.le hu h⟩

/-- Time translation.
Short flow segments advance the coordinate by their duration. -/
theorem translate (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∀ᶠ y : M × ℝ in 𝓝 (p,0), time b (A.act y.2 y.1) = time b y.1 + y.2 := by
  let f := fun y : M × ℝ => ((b y.1).1,(b y.1).2 + y.2)
  have hc : ContinuousAt (fun y : M × ℝ => b y.1) (p,0) :=
    (b.continuousAt hp).comp continuousAt_fst
  have hf : ContinuousAt f (p,0) := hc.fst.prodMk (hc.snd.add continuousAt_snd)
  have ht : f (p,0) ∈ b.target := by simpa [f] using b.map_source hp
  filter_upwards [continuousAt_fst (b.open_source.mem_nhds hp),
    hf (b.open_target.mem_nhds ht)] with y hy hu
  have he : b.symm (f y) = A.act y.2 y.1 := by
    rw [hb.2.2.2.1 _ _ hu,add_comm,← A.add,← hb.2.2.2.1 (b y.1).1 (b y.1).2 (b.map_source hy),
      b.left_inv hy]
  rw [← he,time,b.right_inv hu]
  rfl

end Flows.Anosov.Flow.Heights
