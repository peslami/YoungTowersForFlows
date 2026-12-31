module

public import Flows.Anosov.AdaptedMetric.MetricThreshold
public import Flows.Anosov.AdaptedMetric.MetricForm
public import Flows.Anosov.AdaptedMetric.MetricFlowMetric

/-! # All-time estimates from strict differential inequalities -/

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

open Real
variable {a : ℝ} {q : Forms M}

/-- The scalar differential inequality has coefficient one
in the exponential bound. -/
theorem scalar_bound {f : ℝ → ℝ}
    (hf : ∀ t, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ -a * f t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ exp (-(a*t)) * f 0 := by
  have h : Antitone (fun s => exp (a*s) * f s) := by
    apply antitone_of_deriv_nonpos
    · intro s
      obtain ⟨d,hd,_⟩ := hf s
      exact ((((hasDerivAt_id' s).const_mul a).exp).mul hd).differentiableAt
    intro s
    obtain ⟨d,hd,hh⟩ := hf s
    refine ((((hasDerivAt_id' s).const_mul a).exp).mul hd).deriv.trans_le ?_
    linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (a*s)).le]
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  simpa using h ht

/-- The tangent flow acts by translation on the energy
of a fixed vector in an arbitrary form. -/
theorem along_shift (s t : ℝ) (z : T) :
    along A q (lift A z t) s = along A q z (s+t) := by
  exact congrArg₂ (fun x : M => fun v : Space => q x v v)
    (A.add s t z.1) (A.push_comp s t z.1 z.2)

theorem along_zero (z : T) : along A q z 0 = square q z := by
  have he : A.act 0 = id := funext A.zero
  rw [along,Flow.push,he,mfderiv_id]
  rfl

/-- Integrating the two inequalities uses opposite
signs for the two transported vectors. -/
theorem along_bounds (h : ∀ z ∈ unitVectors A, bounds A q a z)
    (x : M) (v : TangentSpace I₃ x) {t : ℝ} (ht : 0 ≤ t) :
    (v ∈ A.stable x → along A q ⟨x,v⟩ t ≤ exp (-(a*t)) * q x v v) ∧
    (v ∈ A.unstable x → along A q ⟨x,v⟩ (-t) ≤ exp (-(a*t)) * q x v v) := by
  by_cases hv : v = 0
  · simp [hv,along]
  let z : T := ⟨x,v⟩
  change (_ → along A q z t ≤ exp _ * square q z) ∧
    (_ → along A q z (-t) ≤ exp _ * square q z)
  rw [← along_zero A z]
  constructor
  · intro hs
    refine scalar_bound (f := along A q z) (fun s => ?_) ht
    obtain ⟨_,d,hd,hh,_⟩ := scale_bounds A h _ _ (A.push_ne s x hv)
    refine ⟨d,?_,hh ((A.invariant s x v).1.mp hs)⟩
    have hd' := hd.comp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    rw [mul_one] at hd'
    exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun u => by
      change along A q z u = along A q (lift A z s) (u-s)
      rw [along_shift,sub_add_cancel])
  · intro hu
    have he : along A q z 0 = along A q z (-0) := by rw [neg_zero]
    rw [he]
    refine scalar_bound (f := fun u => along A q z (-u)) (fun s => ?_) ht
    obtain ⟨_,d,hd,_,hh⟩ := scale_bounds A h _ _ (A.push_ne (-s) x hv)
    refine ⟨-d,?_,hh ((A.invariant (-s) x v).2.mp hu)⟩
    have hd' := hd.comp_of_eq s ((hasDerivAt_id' s).sub_const s).neg (by simp)
    rw [mul_neg_one] at hd'
    exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun u => by
      change along A q z (-u) = along A q (lift A z (-s)) (-(u-s))
      rw [along_shift,show -(u-s)+ -s = -u by ring])

/-- A smooth witness for CPZ Definition 5.3 follows
from simultaneous approximation of the pullbacks at fixed times. -/
theorem contraction_of_pullbacks [IsManifold I₃ ∞ M]
    (h : ∀ t, (values A).curry t ∈ (realizable A).topologicalClosure) :
    Smoothing.FlowMetric A := by
  obtain ⟨q,hq,a,ha,hs⟩ := unit_bounds A h
  let g := hq.metric (fun x v hv => (scale_bounds A hs x v hv).1)
  let G : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
  have he (x : M) (v : TangentSpace I₃ x) : lengthIn G x v = sqrt (q x v v) := by
    let := G
    exact norm_eq_sqrt_real_inner v
  refine ⟨G,?_,exp (-a/2),⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩,
    fun t ht x => ⟨fun v hv => ?_,fun v hv => ?_⟩⟩
  · let : RiemannianBundle TM := ⟨g.toRiemannianMetric⟩
    infer_instance
  · rw [he,he]
    exact Flow.length_contraction ((along_bounds A hs x v ht).1 hv)
  rw [he,he]
  exact Flow.length_contraction ((along_bounds A hs x v ht).2 hv)

end Flows.Anosov.Smoothing
end
