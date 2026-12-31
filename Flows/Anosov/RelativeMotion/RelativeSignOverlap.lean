module

public import Flows.Anosov.RelativeMotion.RelativeSignedArea

/-! # Orientation across overlapping disks -/

@[expose] public section
open Set Filter Manifold Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {b c : Flow.Chart M} {p : M} {z : Coordinates}
    {f g : ℝ → ℝ}

/-- Derivative on the overlap.
Read the two diagonal entries of the transition map. -/
theorem overlap_deriv (hb : A.Adapted b) (hp : p ∈ b.source)
    (hc : A.Adapted c) (hq : p ∈ c.source)
    (hf : DifferentiableAt ℝ f (b p).1.1) (hg : DifferentiableAt ℝ g (b p).1.2)
    (he : ∀ᶠ w in 𝓝 (b p), (c (b.symm w)).1 = (f w.1.1,g w.1.2)) (v : ℝ × ℝ) :
    (chartVector c p (axis hb hp v)).1 =
      (deriv f (b p).1.1 * v.1,deriv g (b p).1.2 * v.2) := by
  have ht : A.act 0 p ∈ c.source := by rwa [A.zero]
  have hh := flight_deriv hb hp hc ht hf hg
    (by simpa only [flight,Function.comp_apply,A.zero] using he) v
  have h₀ : A.act 0 = id := funext A.zero
  rw [h₀,mfderiv_id] at hh
  exact hh

/-- Orientation change.
The two signed derivatives contribute their product. -/
theorem oriented_change (V : Volume M) (hb : A.Adapted b) (hp : p ∈ b.source)
    (hc : A.Adapted c) (hq : p ∈ c.source)
    (hf : DifferentiableAt ℝ f (b p).1.1) (hg : DifferentiableAt ℝ g (b p).1.2)
    (he : ∀ᶠ w in 𝓝 (b p), (c (b.symm w)).1 = (f w.1.1,g w.1.2)) :
    oriented V b (b p) = (deriv f (b p).1.1 * deriv g (b p).1.2) * oriented V c (c p) := by
  let a := deriv f (b p).1.1
  let d := deriv g (b p).1.2
  have h := overlap_deriv hb hp hc hq hf hg he
  obtain ⟨s,hs⟩ := decompose hc hq (axis hb hp (1,0)) (1,0) a ((h _).trans (by simp [a]))
  obtain ⟨t,ht⟩ := decompose hc hq (axis hb hp (0,1)) (0,1) d ((h _).trans (by simp [d]))
  rw [oriented_eq V hb hp,oriented_eq V hc hq,hs,ht]
  let w := ![A.X p,axis hc hq (1,0),axis hc hq (0,1)]
  let z := Function.update w 2 (d • w 2 + t • w 0)
  have hx : V p (Function.update z 1 (a • z 1 + s • z 0)) = a * V p z :=
    parallel _ _ _ (by decide) _ _
  have hy : V p z = d * V p w := parallel _ _ _ (by decide) _ _
  have hz : ![A.X p,a • axis hc hq (1,0) + s • A.X p,d • axis hc hq (0,1) + t • A.X p] =
      Function.update z 1 (a • z 1 + s • z 0) := by
    funext i
    fin_cases i <;> rfl
  rw [hz,hx,hy,mul_assoc]

end Flows.Anosov.Relative
