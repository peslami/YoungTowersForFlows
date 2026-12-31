module

public import Flows.Anosov.AdaptedMetric.AppendixWindow
public import Flows.Anosov.Equilibrium.EquilibriumActionTangent
public import Flows.Anosov.Visits.ReverseTime

/-! # Symmetric averages of tangent energy -/

@[expose] public section
open Set Manifold Bundle Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- The averaged squared norm uses a symmetric
interval of duration twice T, without division by its length. -/
def averagedEnergy (T : ℝ) (x : M) (v : TangentSpace I₃ x) :=
  ∫ t in -T..T, A.tangentEnergy x v t

/-- Elapsing time translates the interval of integration. -/
theorem average_shift (T t : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.averagedEnergy T (A.act t x) (A.push t x v) = Flows.Anosov.Equilibrium.window (A.tangentEnergy x v) T t := by
  unfold averagedEnergy Flows.Anosov.Equilibrium.window
  simp_rw [A.energy_add]
  rw [intervalIntegral.integral_comp_add_right (f := A.tangentEnergy x v),add_comm (-T),
    ← sub_eq_add_neg,add_comm T]

/-- The reversed flow gives the same squared norm. -/
theorem average_backward (T : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.backward.averagedEnergy T x v = A.averagedEnergy T x v := by
  change (∫ t in -T..T, A.tangentEnergy x v (-t)) = _
  rw [intervalIntegral.integral_comp_neg (A.tangentEnergy x v),neg_neg]
  rfl

/-- The original hyperbolicity bound controls each
pair of times, even when the first time is negative. -/
theorem energy_comparison {C c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x, ∀ v ∈ A.stable x,
      A.len (A.act t x) (A.push t x v) ≤ C * exp (-c*t) * A.len x v)
    {x : M} {v : TangentSpace I₃ x} (hv : v ∈ A.stable x) (u t : ℝ) (hst : u ≤ t) :
    A.tangentEnergy x v t ≤ C ^ 2 * exp (-((2*c)*(t-u))) * A.tangentEnergy x v u := by
  have hs := (A.invariant u x v).1.mp hv
  have hh := h (t-u) (sub_nonneg.mpr hst) _ _ hs
  have hn : 0 ≤ A.len (A.act (t-u) (A.act u x)) (A.push (t-u) (A.act u x) (A.push u x v)) :=
    by let := A.metric; exact norm_nonneg _
  have H : A.tangentEnergy (A.act u x) (A.push u x v) (t-u) ≤
      (C * exp (-c*(t-u)) * A.len (A.act u x) (A.push u x v))^2 :=
    pow_le_pow_left₀ hn hh 2
  rw [A.energy_add,sub_add_cancel,mul_pow,mul_pow,sq (exp _),← exp_add,
    show -c*(t-u)+ -c*(t-u) = -((2*c)*(t-u)) by ring] at H
  exact H

/-- The same positive window and the same rate
work on both invariant lines and at every real time. -/
theorem averaged_contraction :
    ∃ T a : ℝ, 0 < T ∧ 0 < a ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
      (∀ v ∈ A.stable x, A.averagedEnergy T (A.act t x) (A.push t x v) ≤
        exp (-(a*t)) * A.averagedEnergy T x v) ∧
      (∀ v ∈ A.unstable x, A.averagedEnergy T (A.act (-t) x) (A.push (-t) x v) ≤
        exp (-(a*t)) * A.averagedEnergy T x v) := by
  obtain ⟨C,c,hC,hc,h⟩ := A.hyperbolic
  obtain ⟨T,a,hT,ha,hg⟩ := common_window (sq_pos_of_pos hC) (by positivity : 0 < 2*c)
  have hh (B : Flow M)
      (hB : ∀ t : ℝ, 0 ≤ t → ∀ x, ∀ v ∈ B.stable x,
        B.len (B.act t x) (B.push t x v) ≤ C * exp (-c*t) * B.len x v)
      (t : ℝ) (ht : 0 ≤ t) (x : M) (v : TangentSpace I₃ x) (hv : v ∈ B.stable x) :
      B.averagedEnergy T (B.act t x) (B.push t x v) ≤
        exp (-(a*t)) * B.averagedEnergy T x v := by
    let := B.smooth
    have hf : Continuous (B.tangentEnergy x v) :=
      B.energy_continuous.comp (continuous_id.prodMk
        (continuous_const (y := (⟨x,v⟩ : TangentBundle I₃ M))))
    have hv' := hg _ hf (fun _ => sq_nonneg _) (B.energy_comparison hB hv) t ht
    rw [B.average_shift]
    simpa only [Flows.Anosov.Equilibrium.window,zero_sub,zero_add,averagedEnergy]
      using hv'
  refine ⟨T,a,hT,ha,fun t ht x => ⟨hh A (fun u hu y => (h u hu y).1) t ht x,?_⟩⟩
  intro v hv
  have H := hh A.backward (fun u hu y => (h u hu y).2) t ht x v hv
  rw [A.average_backward,A.average_backward] at H
  exact H

/-- The integral depends continuously on the initial
tangent vector, including at the zero section. -/
theorem average_continuous (T : ℝ) :
    letI := A.smooth
    Continuous (fun v : TangentBundle I₃ M => A.averagedEnergy T v.1 v.2) := by
  let := A.smooth
  have h := A.energy_continuous.comp (f := Prod.swap) continuous_swap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v : TangentBundle I₃ M => A.tangentEnergy v.1 v.2)
      h (-T) T

/-- Every nonzero tangent vector has positive energy
on every nondegenerate symmetric interval. -/
theorem average_positive {T : ℝ} (ht : 0 < T) {x : M} {v : TangentSpace I₃ x} (hv : v ≠ 0) :
    0 < A.averagedEnergy T x v := by
  let := A.smooth
  have hf : Continuous (A.tangentEnergy x v) :=
    A.energy_continuous.comp (continuous_id.prodMk
      (continuous_const (y := (⟨x,v⟩ : TangentBundle I₃ M))))
  exact intervalIntegral.integral_pos (by linarith : -T < T) hf.continuousOn
    (fun _ _ => sq_nonneg _) ⟨0,⟨by linarith,ht.le⟩,sq_pos_of_pos (A.len_pos _ (A.push_ne 0 x hv))⟩

end Flows.Anosov.Flow
end
