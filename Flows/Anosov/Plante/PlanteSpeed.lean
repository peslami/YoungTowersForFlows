module

public import Flows.Anosov.Plante.PlanteIntegral

/-! # The common speed of the corrected clocks -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}
    (G : F.Integral)

/-- Derivative in a patch.
Identify the time derivative by the chain rule. -/
theorem local_derivative (hi : x ∈ F.U i) :
    HasDerivAt (fun t => G.f i (A.act t x)) (rate A (G.f i) x) 0 := by
  have h := A.trajectories x 0
  have h₁ : MDifferentiableAt I₃ I₁ (G.f i) (A.act 0 x) := by
    rw [A.zero]
    exact (G.smooth i x hi).mdifferentiableAt one_ne_zero
  have hd := h₁.comp 0 h.mdifferentiableAt
  have he := mfderiv_comp_apply 0 h₁ h.mdifferentiableAt 1
  rw [mfderiv_eq_fderiv,h.mfderiv] at he
  have hh : fderiv ℝ (G.f i ∘ fun t => A.act t x) 0 1 = rate A (G.f i) x := by
    refine he.trans ?_
    change mfderiv I₃ I₁ (G.f i) _ ((1:ℝ) • A.X _) = _
    rw [one_smul,A.zero]
    rfl
  rw [← hh]
  exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt

/-- Continuity of the local rate.
Use continuity of the tangent map in the patch. -/
theorem local_rate (hi : x ∈ F.U i) : ContinuousAt (rate A (G.f i)) x := by
  let := A.smooth
  let p := (⟨x,A.X x⟩ : TangentBundle I₃ M)
  have h : Continuous (fun z : TangentBundle I₁ ℝ => (z.2 : ℝ)) :=
    (tangentBundleModelSpaceHomeomorph (I := I₁)).continuous.snd
  exact h.continuousAt.comp (((G.smooth i x hi).continuousAt_tangentMap
    (x₀ := p) (by decide)).comp (f := fun x : M => (⟨x,A.X x⟩ : TangentBundle I₃ M)) A.generator.continuous.continuousAt)

/-- Global speed.
Evaluate the rate in one patch through each point. -/
def speed (x : M) := rate A (G.f (F.covers x).choose) x

/-- Independence of the patch.
Differentiate the constant difference on each overlap. -/
theorem speed_eq (hi : x ∈ F.U i) : G.speed x = rate A (G.f i) x := by
  let j := (F.covers x).choose
  have hj : x ∈ F.U j := (F.covers x).choose_spec
  obtain ⟨n,hn⟩ := G.transition i j x hi hj
  have hg : Tendsto (fun t => A.act t x) (𝓝 0) (𝓝 x) := by
    simpa only [A.zero] using (A.trajectories x 0).mdifferentiableAt.continuousAt.tendsto
  refine (G.local_derivative hj).unique (((G.local_derivative hi).add_const (n:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hg.eventually hn] with t ht
  exact sub_eq_iff_eq_add'.mp ht

/-- Continuity of speed.
Work locally in any patch containing the point. -/
theorem continuous_speed : Continuous G.speed := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i,hi⟩ := F.covers p
  apply (G.local_rate hi).congr
  filter_upwards [(F.openU i).mem_nhds hi] with y hy
  exact (G.speed_eq hy).symm

/-- Uniform speed bounds.
Use the bounds of the integral atlas. -/
theorem bounds (x : M) : G.speed x ∈ Icc 1 G.D := by
  obtain ⟨i,hi⟩ := F.covers x
  obtain ⟨v,hv,hd⟩ := G.derivative _ _ hi
  rwa [G.speed_eq hi,(G.local_derivative hi).unique hd]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
