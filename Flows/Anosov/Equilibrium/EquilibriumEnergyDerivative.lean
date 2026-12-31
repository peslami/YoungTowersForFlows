module

public import Flows.Anosov.Equilibrium.EquilibriumTangentTrajectory

/-! # Differentiating tangent energy -/

@[expose] public section
open Set Manifold Filter Bundle MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {t : ℝ}

/-- Energy rate.
Differentiate in the direction of the tangent flow. -/
def energyRate (A : Flow M) (b : Chart M) (z : Coordinates × Coordinates) :=
  fderiv ℝ (chartEnergy A b) z (velocity A b z.1,fderiv ℝ (velocity A b) z.1 z.2)

/-- Energy in coordinates.
Recover the squared length at the original point. -/
theorem energy_coords (A : Flow M) (hb : Smooth b) (hp : p ∈ b.source)
    (v : TangentSpace I₃ p) :
    chartEnergy A b (b p,coords b p v) = A.len p v ^ 2 := by
  exact congrArg₂ (fun q : M => fun w : Space => A.len q w ^ 2)
    (b.left_inv hp) (hb.left hp v)

/-- Translated energy.
Recover the energy of the pushed vector. -/
theorem energy_translate (A : Flow M) (hb : Smooth b) (hp : p ∈ b.source)
    (ht : A.act t p ∈ b.source) (v : TangentSpace I₃ p) :
    chartEnergy A b (trajectory A b (b p) t,
      fderiv ℝ (fun y => trajectory A b y t) (b p) (coords b p v)) = A.tangentEnergy p v t := by
  have h₁ := (hb.2.contMDiffAt (b.open_target.mem_nhds (b.map_source hp))).mdifferentiableAt
    (by decide)
  have h₂ := (A.spatial t (b.symm (b p))).mdifferentiableAt (by decide)
  have hy : A.act t (b.symm (b p)) ∈ b.source := by rwa [b.left_inv hp]
  have h₃ := (hb.1.contMDiffAt (b.open_source.mem_nhds hy)).mdifferentiableAt (by decide)
  have he := mfderiv_comp_apply (b p) h₃ (h₂.comp _ h₁) (coords b p v)
  rw [mfderiv_eq_fderiv,mfderiv_comp_apply _ h₂ h₁,hb.left hp v] at he
  have hv : fderiv ℝ (fun y => trajectory A b y t) (b p) (coords b p v) =
      (coords b (A.act t p) (A.push t p v) : Coordinates) := by
    refine he.trans ?_
    exact congrArg (fun q => (coords b (A.act t q) (A.push t q (v : Space)) : Coordinates))
      (b.left_inv hp)
  rw [hv,trajectory,b.left_inv hp]
  exact energy_coords A hb ht (A.push t p v)

/-- Energy derivative.
Apply the chain rule along the tangent trajectory. -/
theorem energy_derivative (A : Flow M) (hb : Smooth b) (hp : p ∈ b.source)
    (v : TangentSpace I₃ p) :
    HasDerivAt (A.tangentEnergy p v) (energyRate A b (b p,coords b p v)) 0 := by
  let g := fun t => (trajectory A b (b p) t,
    fderiv ℝ (fun y => trajectory A b y t) (b p) (coords b p v))
  have hg : g 0 = (b p,(coords b p v : Coordinates)) := by
    have he : (fun y => trajectory A b y 0) =ᶠ[𝓝 (b p)] id := by
      filter_upwards [b.open_target.mem_nhds (b.map_source hp)] with y hy
      simp only [trajectory,A.zero,b.right_inv hy,id_eq]
    exact Prod.ext he.eq_of_nhds (by
      dsimp only [g]
      rw [he.fderiv_eq,fderiv_id]
      rfl)
  have hc : ContDiffAt ℝ 2 (chartEnergy A b) (g 0) := by
    rw [hg]
    exact chart_energy_regular A hb (b.map_source hp)
  have h := (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (tangent_trajectory A hb (b.map_source hp) (coords b p v))
  change HasDerivAt (chartEnergy A b ∘ g) (fderiv ℝ (chartEnergy A b) (g 0) _) 0 at h
  rw [hg] at h
  apply h.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t => A.act t p) 0 :=
    (A.joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [ht (b.open_source.mem_nhds (show A.act 0 p ∈ b.source by rwa [A.zero]))]
    with t ht'
  exact (energy_translate A hb hp ht' v).symm

end Flows.Anosov.Flow.Normal
