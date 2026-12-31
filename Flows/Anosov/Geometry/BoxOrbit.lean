module

public import Flows.Anosov.Geometry.Adapted
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Unit speed flow coordinates -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Labels
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
  {p : M} {f : M → Coordinates} {h : ℝ}


/-- Unit flow speed.
Require zero derivative of the two labels and unit derivative of time along the generator. -/
def Speed (A : Flow M) (f : M → Coordinates) (p : M) : Prop :=
  ContMDiffAt I₃ Iᶜ 1 f p ∧ mfderiv I₃ Iᶜ f p (A.X p) = ((0,0),1)

/-- Derivative along an orbit.
Differentiate the coordinates along the integral curve of the generator. -/
theorem orbit_deriv {t : ℝ} (hs : Speed A f (A.act t p)) :
    HasDerivAt (fun s => f (A.act s p)) ((0,0),(1:ℝ)) t := by
  have h := A.trajectories p t
  have hd := (hs.1.mdifferentiableAt one_ne_zero).comp t h.mdifferentiableAt
  have he := mfderiv_comp_apply t (hs.1.mdifferentiableAt one_ne_zero) h.mdifferentiableAt 1
  rw [mfderiv_eq_fderiv,h.mfderiv] at he
  have he' : fderiv ℝ (f ∘ fun t => A.act t p) t 1 = ((0,0),1) := by
    refine he.trans ?_
    change mfderiv I₃ Iᶜ f _ ((1:ℝ) • A.X _) = _
    rw [one_smul]
    exact hs.2
  rw [← he']
  exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt

/-- Flow in the new coordinates.
Use constant speed on the whole orbit interval. -/
theorem orbit (hh : 0 < h) (hs : ∀ t ∈ Ioo (-h) h, Speed A f (A.act t p)) :
    ∀ t ∈ Ioo (-h) h, f (A.act t p) = ((f p).1,t + (f p).2) := by
  let F := fun t => f (A.act t p)
  let G := fun t => ((f p).1,t + (f p).2)
  have hF : ∀ t ∈ Ioo (-h) h, HasDerivAt F ((0,0),(1:ℝ)) t := fun t ht => orbit_deriv (hs t ht)
  have hG (t : ℝ) : HasDerivAt G ((0,0),(1:ℝ)) t :=
    (hasDerivAt_const t (f p).1).prodMk ((hasDerivAt_id' t).add_const _)
  have e := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hG t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv.trans (hG t).deriv.symm)
    (show (0:ℝ) ∈ Ioo (-h) h from ⟨neg_neg_of_pos hh,hh⟩) (by simp [F,G,A.zero])
  exact fun _ ht => e ht


end Flows.Anosov.Flow.Labels
