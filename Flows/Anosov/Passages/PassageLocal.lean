module

public import Flows.Anosov.Passages.PassageEquality
public import Flows.Anosov.Geometry.CurveInverse

/-! # Local Hölder bounds in the plane -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
open Charts
variable {p : ℝ × ℝ} {u v : ℝ × ℝ → ℝ} {η : ℝ}

/-- Local Hölder estimate.
Require continuity and a common bound for nearby pairs of points. -/
def Local (η : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ContinuousAt u p ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (p,p),
    |u z.1-u z.2| ≤ C * ‖z.1-z.2‖^η

section

/-- Constant function.
Use the zero bound. -/
theorem Local.constant (c : ℝ) : Local η (fun _ => c) p :=
  ⟨continuousAt_const,0,le_rfl,Eventually.of_forall (by simp)⟩

/-- Continuously differentiable function.
Use a local Lipschitz bound on a small ball. -/
theorem Local.of_one (hu : ContDiffAt ℝ 1 u p) (he : 0 ≤ η) (he' : η ≤ 1) : Local η u p := by
  obtain ⟨K,V,hV,h⟩ := bounded_lipschitz hu
  have hK := (norm_nonneg _).trans (h p (mem_of_mem_nhds hV)).1
  refine ⟨hu.continuousAt,K,hK,?_⟩
  filter_upwards [continuousAt_fst hV,continuousAt_snd hV,HolderDerivative.short_pairs p]
    with z hz hw hr
  rw [← Real.norm_eq_abs]
  apply ((h _ hz).2 _ hw).trans
  apply mul_le_mul_of_nonneg_left _ hK
  simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr he he'

/-- Directional derivative.
Evaluate a Hölder differential on a fixed direction. -/
theorem Local.directional (hu : HolderDerivative η u p) (w : ℝ × ℝ) :
    Local η (fun z => fderiv ℝ u z w) p := by
  obtain ⟨C,hC,h⟩ := hu.2
  refine ⟨(hu.1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const,
    C*‖w‖,by positivity,?_⟩
  filter_upwards [h] with z hz
  rw [← Real.norm_eq_abs,mul_right_comm]
  exact ((fderiv ℝ u z.1-fderiv ℝ u z.2).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Local boundedness.
Use continuity at the given point. -/
theorem Local.bound (hu : Local η u p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 p, |u z| ≤ K :=
  ⟨|u p|+1,by positivity,hu.1.abs.eventually (ge_mem_nhds (by linarith))⟩

end
end Flows.Anosov.Passage.Mixed
