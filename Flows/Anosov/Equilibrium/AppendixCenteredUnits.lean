module

public import Flows.Anosov.Equilibrium.AppendixSegmentUnits

/-! # Uniform unit intervals from centered regular arcs -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b r z : ℝ}

/-- Centering with prescribed velocity.
Translate the parameter and choose the sign determined by the given velocity. -/
theorem center_units (h : ∀ t ∈ Ioo a b, A.UnitAt γ t)
    (hr : 0 < r) (hl : a < z-r) (hu : z+r < b) (x : ℝ)
    (v : TangentSpace I₃ (γ z)) (hv : v ∈ A.unstable (γ z)) (hn : A.len (γ z) v = 1) :
    ∃ σ : ℝ → M, σ x = γ z ∧ curveVelocity σ x = v ∧
      ∀ t ∈ Icc (x-r) (x+r), A.UnitAt σ t := by
  have hz := h z ⟨by linarith,by linarith⟩
  obtain ⟨d,hd,he⟩ := unit_sign _ v hz.tangent hz.unit hv hn
  let u := fun t : ℝ => d*(t-x)+z
  have hx : u x = z := by simp [u]
  have hf (t : ℝ) : HasDerivAt u d t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const x).const_mul d).add_const z
  have hg : ContDiff ℝ 1 u := by unfold u; fun_prop
  have hh (t : ℝ) (ht : t ∈ Icc (x-r) (x+r)) :
      A.UnitAt (γ ∘ u) t ∧ curveVelocity (γ ∘ u) t = d • curveVelocity γ (u t) := by
    have hp : |d*(t-x)| ≤ r := by
      rw [abs_mul,hd,one_mul,abs_le]
      constructor <;> linarith [ht.1,ht.2]
    have hm := h (u t) (by
      unfold u
      constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2])
    exact unit_change hm.smooth hm.tangent (hg.contDiffAt) (hf t)
      (by rw [hd,one_mul]; exact hm.unit)
  refine ⟨γ ∘ u,congrArg γ hx,?_,fun t ht => (hh t ht).1⟩
  rw [(hh x ⟨by linarith,by linarith⟩).2,hx]
  exact he

/-- Uniform local parametrizations.
Only lower bounds for the lengths to the two endpoints are required. -/
theorem unit_intervals (hr : 0 < r)
    (h : ∀ p : M, ∃ (γ : ℝ → M) (a z b : ℝ), A.UnstableSegment γ a b ∧
      z ∈ Icc a b ∧ γ z = p ∧ r < A.arcCoord γ a z ∧
      r < A.arcCoord γ a b - A.arcCoord γ a z) :
    A.UnitIntervals r := by
  intro x p v hv hn
  obtain ⟨γ,a,z,b,hg,hz,rfl,hl,hu⟩ := h p
  obtain ⟨σ,he,hs⟩ := hg.normalized
  have hh (q : M) (e : σ (A.arcCoord γ a z) = q)
      (w : TangentSpace I₃ q) (hw : w ∈ A.unstable q) (hn' : A.len q w = 1) :
      ∃ τ : ℝ → M, τ x = q ∧ curveVelocity τ x = w ∧
        ∀ t ∈ Icc (x-r) (x+r), A.UnitAt τ t := by
    subst q
    exact center_units hs hr (by linarith : 0 < A.arcCoord γ a z-r)
      (by linarith) x w hw hn'
  exact hh _ (he z hz) v hv hn

end Flows.Anosov.Flow
