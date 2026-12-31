module

public import Flows.Anosov.AdaptedMetric.MetricSphere

/-! # Strict inequalities for the endpoint energies -/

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
variable {r a : ℝ}

/-- The energy contraction estimate at every starting point
bounds the derivative at zero by the same rate. -/
theorem endpoint_bound
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x, ∀ v ∈ A.stable x,
      A.averagedEnergy r (A.act t x) (A.push t x v) ≤
        exp (-(a*t)) * A.averagedEnergy r x v)
    (x : M) (v : TangentSpace I₃ x) (hv : v ∈ A.stable x) :
    A.tangentEnergy x v r - A.tangentEnergy x v (-r) ≤ -a * A.averagedEnergy r x v := by
  let := A.smooth
  have hf : Continuous (A.tangentEnergy x v) :=
    A.energy_continuous.comp (continuous_id.prodMk
      (continuous_const (y := (⟨x,v⟩ : T))))
  have hn : Antitone (fun t => exp (a*t) * Equilibrium.window (A.tangentEnergy x v) r t) := by
    intro s t hst
    have hh := h (t-s) (sub_nonneg.mpr hst) _ (A.push s x v) ((A.invariant s x v).1.mp hv)
    rw [show -(a*(t-s)) = a*s-a*t by ring,exp_sub,div_mul_eq_mul_div,
      le_div_iff₀ (exp_pos _)] at hh
    have he : A.averagedEnergy r (A.act (t-s) (A.act s x))
        (A.push (t-s) (A.act s x) (A.push s x v)) = Equilibrium.window (A.tangentEnergy x v) r t := by
      refine (congrArg₂ (fun p : M => fun w : Space => A.averagedEnergy r p w)
        (A.add (t-s) s x) (A.push_comp (t-s) s x v)).trans ?_
      rw [sub_add_cancel,A.average_shift]
    rw [he,A.average_shift,mul_comm (Equilibrium.window _ _ _)] at hh
    exact hh
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul a).exp).mul (window_deriv hf r 0)
  have hs := hd.deriv.symm.trans_le hn.deriv_nonpos
  simp only [zero_add,zero_sub,mul_zero,exp_zero,mul_one,one_mul] at hs
  have he : Equilibrium.window (A.tangentEnergy x v) r 0 = A.averagedEnergy r x v := by
    simp only [Equilibrium.window,zero_sub,zero_add,Flow.averagedEnergy]
  rw [he] at hs
  linarith only [hs]

/-- Both signs hold with one half-width and one rate. -/
theorem endpoint_signs :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ ∀ x v,
      (v ∈ A.stable x →
        A.tangentEnergy x v r - A.tangentEnergy x v (-r) ≤ -a * A.averagedEnergy r x v) ∧
      (v ∈ A.unstable x →
        A.tangentEnergy x v (-r) - A.tangentEnergy x v r ≤ -a * A.averagedEnergy r x v) := by
  obtain ⟨r,a,hr,ha,h⟩ := A.averaged_contraction
  refine ⟨r,a,hr,ha,fun x v => ⟨endpoint_bound A (fun t ht y => (h t ht y).1) x v,?_⟩⟩
  intro hv
  have hb : ∀ t : ℝ, 0 ≤ t → ∀ y, ∀ w ∈ A.backward.stable y,
      A.backward.averagedEnergy r (A.backward.act t y) (A.backward.push t y w) ≤
        exp (-(a*t)) * A.backward.averagedEnergy r y w := by
    intro t ht y w hw
    rw [A.average_backward,A.average_backward]
    exact (h t ht y).2 _ hw
  have hh := endpoint_bound A.backward hb x v hv
  rw [A.average_backward] at hh
  change A.tangentEnergy x v (-r) - A.tangentEnergy x v (- -r) ≤ _ at hh
  rwa [neg_neg] at hh

end Flows.Anosov.Smoothing
end
