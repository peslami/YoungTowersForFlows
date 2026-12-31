module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Pointwise limits of fields in finite-dimensional charts -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
  {K η : ℝ} {x y : E}

/-- First order remainder.
Intersect the convex chart with the closed ball of radius ‖y-x‖
to control the derivative along the entire segment. -/
theorem remainder (hU : Convex ℝ U) (hK : 0 ≤ K) (he : 0 ≤ η)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hh : ∀ z ∈ U, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖z - x‖ ^ η)
    (hx : x ∈ U) (hy : y ∈ U) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ K * ‖y-x‖ ^ η * ‖y-x‖ := by
  let V := U ∩ Metric.closedBall x ‖y-x‖
  have hv : Convex ℝ V := hU.inter (convex_closedBall _ _)
  have hx' : x ∈ V := ⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hy' : y ∈ V := ⟨hy,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
  apply hv.norm_image_sub_le_of_norm_fderiv_le' (fun z (hz : z ∈ V) => hf z hz.1) _ hx' hy'
  intro z hz
  exact (hh z hz.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hz.2) he) hK)

variable {g : ℕ → E → F} {L : E →L[ℝ] F}

/-- Derivative at a cluster point.
Pass to the limit in the uniform remainder estimate while
requiring derivative convergence only at the base point. -/
theorem derivative_of_cluster (hU : Convex ℝ U) (ho : IsOpen U)
    (hK : 0 ≤ K) (he : 0 < η)
    (hf : ∀ n z, z ∈ U → DifferentiableAt ℝ (g n) z)
    (hh : ∀ n z, z ∈ U →
      ‖fderiv ℝ (g n) z - fderiv ℝ (g n) x‖ ≤ K * ‖z - x‖ ^ η)
    (hl : ∀ z ∈ U, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (hx : x ∈ U) (hd : Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 L)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h₀ : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 x) |>.sub (tendsto_const_nhds (x := x))).norm
  have h₁ : Tendsto (fun y => K * ‖y-x‖ ^ η) (𝓝 x) (𝓝 0) := by
    simpa using (h₀.rpow_const_nhds_zero he).const_mul K
  filter_upwards [ho.mem_nhds hx,h₁.eventually (gt_mem_nhds hc)] with y hy hcy
  have h₂ := ((hl y hy).sub (hl x hx)).sub (((ContinuousLinearMap.apply ℝ F (y-x)).continuous.tendsto L).comp hd)
  exact (le_of_tendsto h₂.norm (Eventually.of_forall (fun n =>
    remainder hU hK he.le (hf n) (hh n) hx hy))).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hcy) (norm_nonneg _))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : ℝ}

/-- Simultaneous derivative limits.
Compactness gives one subsequence for both endpoints.
The common Hölder bound therefore passes to their limits. -/
theorem limit_pair (hU : Convex ℝ U) (ho : IsOpen U)
    (hK : 0 ≤ K) (he : 0 < η)
    (hf : ∀ n z, z ∈ U → DifferentiableAt ℝ (g n) z)
    (hb : ∀ n z, z ∈ U → ‖fderiv ℝ (g n) z‖ ≤ B)
    (hh : ∀ n u, u ∈ U → ∀ v ∈ U,
      ‖fderiv ℝ (g n) u - fderiv ℝ (g n) v‖ ≤ K * ‖u-v‖ ^ η)
    (hl : ∀ z ∈ U, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (hx : x ∈ U) (hy : y ∈ U) :
    DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ B ∧
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x-y‖ ^ η := by
  let := FiniteDimensional.proper ℝ (E →L[ℝ] F)
  let S := Metric.closedBall (0 : E →L[ℝ] F) B
  have hS : IsCompact S := isCompact_closedBall _ _
  let d := fun n => (fderiv ℝ (g n) x,fderiv ℝ (g n) y)
  have hd (n : ℕ) : d n ∈ S ×ˢ S := by
    simpa [d,S] using And.intro (hb n x hx) (hb n y hy)
  obtain ⟨⟨P,Q⟩,hm,φ,hφ,hc⟩ := (hS.prod hS).tendsto_subseq hd
  have hd' {z : E} (hz : z ∈ U) {R : E →L[ℝ] F}
      (hr : Tendsto (fun n => fderiv ℝ (g (φ n)) z) atTop (𝓝 R)) : HasFDerivAt f R z :=
    derivative_of_cluster (g := g ∘ φ) hU ho hK he
      (fun n => hf (φ n)) (fun n a ha => hh (φ n) a ha z hz)
      (fun a ha => (hl a ha).comp hφ.tendsto_atTop) hz hr
  have hP : HasFDerivAt f P x := hd' hx hc.fst_nhds
  have hQ : HasFDerivAt f Q y := hd' hy hc.snd_nhds
  rw [hP.fderiv,hQ.fderiv]
  refine ⟨hP.differentiableAt,by simpa [S] using hm.1,?_⟩
  exact le_of_tendsto (hc.fst_nhds.sub hc.snd_nhds).norm
    (Eventually.of_forall (fun n => hh (φ n) x hx y hy))

/-- Regularity of the limit.
The uniform derivative bounds imply continuity of the limiting
derivative and preserve the exponent on the open chart. -/
theorem limit (hU : Convex ℝ U) (ho : IsOpen U)
    (hK : 0 ≤ K) (he : 0 < η)
    (hf : ∀ n z, z ∈ U → DifferentiableAt ℝ (g n) z)
    (hb : ∀ n z, z ∈ U → ‖fderiv ℝ (g n) z‖ ≤ B)
    (hh : ∀ n u, u ∈ U → ∀ v ∈ U,
      ‖fderiv ℝ (g n) u - fderiv ℝ (g n) v‖ ≤ K * ‖u-v‖ ^ η)
    (hl : ∀ z ∈ U, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    ContDiffOn ℝ 1 f U ∧ (∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ B) ∧
      ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ K * ‖u-v‖ ^ η := by
  have h := fun {x y : E} (hx : x ∈ U) (hy : y ∈ U) =>
    limit_pair hU ho hK he hf hb hh hl hx hy
  refine ⟨?_,fun _ hx => (h hx hx).2.1,fun _ hx _ hy => (h hx hy).2.2⟩
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
    ⟨fun _ hx => (h hx hx).1.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have h₀ : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x) |>.sub (tendsto_const_nhds (x := x))).norm
  have h₁ : Tendsto (fun y => K * ‖y-x‖ ^ η) (𝓝 x) (𝓝 0) := by
    simpa using (h₀.rpow_const_nhds_zero he).const_mul K
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ho.mem_nhds hx,h₁.eventually (gt_mem_nhds hε)] with y hy h'
  rw [dist_eq_norm]
  exact (h hy hx).2.2.trans_lt h'

end Flows.Anosov.Charts
