module

public import Flows.Anosov.AdaptedMetric.MetricPairs
public import Flows.Anosov.Equilibrium.EquilibriumEnergyDerivative

/-! # Chart expression for the tangent flow -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open Flows.Anosov.Flow Flow.Normal Charts
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {b : Chart M}

/-- Charts smooth to every order, including the inverse. -/
def full (b : Chart M) :=
  ContMDiffOn I₃ Iᶜ ∞ b b.source ∧ ContMDiffOn Iᶜ I₃ ∞ b.symm b.target

theorem full.three (h : full b) : Smooth b :=
  ⟨h.1.of_le (by simp),h.2.of_le (by simp)⟩

/-- Such charts cover the manifold. -/
theorem full_chart (p : M) [IsManifold I₃ ∞ M] :
    ∃ b : Chart M, p ∈ b.source ∧ full b := by
  let c := chartAt Space p
  let e : Space ≃L[ℝ] Coordinates := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Space,Coordinates,Module.finrank_prod])
  let d := e.toHomeomorph.toOpenPartialHomeomorph
  have hc : ContMDiffOn I₃ I₃ ∞ c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn I₃ I₃ ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiff I₃ Iᶜ ∞ d := e.contDiff.contMDiff
  have hd' : ContMDiff Iᶜ I₃ ∞ d.symm := e.symm.contDiff.contMDiff
  exact ⟨c.trans d,⟨mem_chart_source _ _,mem_univ _⟩,
    (hd.comp_contMDiffOn hc).mono inter_subset_left,
    hc'.comp hd'.contMDiffOn (fun _ hz => hz.2)⟩

/-- Chart coordinates of a tangent vector and its
velocity along the lifted flow. -/
def localPoint (b : Chart M) (z : T) : Coordinates × Coordinates :=
  (b z.1,coords b z.1 z.2)

def localSpeed (b : Chart M) (z : T) : Coordinates × Coordinates :=
  (velocity A b (b z.1), fderiv ℝ (velocity A b) (b z.1) (coords b z.1 z.2))

def lift (z : T) (t : ℝ) : T := tangentMap I₃ I₃ (A.act t) z

/-- Both entries of the tangent curve have the required
derivatives at time zero. -/
theorem local_curve {z : TangentBundle I₃ M} (hb : Smooth b) (hp : z.1 ∈ b.source) :
    HasDerivAt (fun t => localPoint b (lift A z t)) (localSpeed A b z) 0 := by
  obtain ⟨p,v⟩ := z
  change p ∈ b.source at hp
  apply (tangent_trajectory A hb (b.map_source hp) (coords b p v)).congr_of_eventuallyEq
  have ht : ContinuousAt (fun t => A.act t p) 0 :=
    (A.joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [ht (b.open_source.mem_nhds (show A.act 0 p ∈ b.source by rwa [A.zero]))]
    with t ht'
  have h₁ := (hb.2.contMDiffAt (b.open_target.mem_nhds (b.map_source hp))).mdifferentiableAt
    (by decide)
  have h₂ := (A.spatial t (b.symm (b p))).mdifferentiableAt (by decide)
  have hy : A.act t (b.symm (b p)) ∈ b.source := by rwa [b.left_inv hp]
  have h₃ := (hb.1.contMDiffAt (b.open_source.mem_nhds hy)).mdifferentiableAt (by decide)
  have he := mfderiv_comp_apply (b p) h₃ (h₂.comp _ h₁) (coords b p v)
  rw [mfderiv_eq_fderiv,mfderiv_comp_apply _ h₂ h₁,hb.left hp v] at he
  refine Prod.ext ?_ ?_
  · change b (A.act t p) = b (A.act t (b.symm (b p)))
    rw [b.left_inv hp]
  have hv : fderiv ℝ (fun y => trajectory A b y t) (b p) (coords b p v) =
      (coords b (A.act t p) (A.push t p v) : Coordinates) := by
    refine he.trans ?_
    exact congrArg (fun q => (coords b (A.act t q) (A.push t q (v : Space)) : Coordinates))
      (b.left_inv hp)
  exact hv.symm

/-- The coordinate map on the tangent bundle is smooth
over the chart source. -/
theorem local_smooth {z : TangentBundle I₃ M} [IsManifold I₃ ∞ M] (hb : full b) (hp : z.1 ∈ b.source) :
    ContMDiffAt (I₃).tangent Iᵖ ∞ (localPoint b) z := by
  have h : ContMDiffAt (I₃).tangent (Iᶜ).tangent ∞ (tangentMap I₃ Iᶜ b) z :=
    (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).contMDiffAt_tangentMap
      (by simp)
  have hu : ContMDiffAt (I₃).tangent Iᶜ ∞ (fun y : T => b y.1) z :=
    (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).comp z (contMDiffAt_proj TM)
  have hv : ContMDiffAt (I₃).tangent Iᶜ ∞ (fun y : T => (coords b y.1 y.2 : Coordinates)) z :=
    ((contMDiff_snd_tangentBundle_modelSpace Coordinates Iᶜ) _).comp z h
  exact hu.prodMk_space hv

end Flows.Anosov.Smoothing
end
