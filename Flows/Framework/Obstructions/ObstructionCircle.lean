module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Persistence of an isolated zero -/

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section

variable {r a : ℝ} {d : ℂ → ℂ} {U : Set ℂ}

/-- Minimum modulus on a disk.
Apply the maximum modulus principle to the reciprocal when there is no zero. -/
theorem disk_lower (hr : 0 < r) (ha : 0 < a)
    (hd : AnalyticOnNhd ℂ d (closedBall 0 r))
    (hn : ∀ z ∈ closedBall (0 : ℂ) r, d z ≠ 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, a ≤ ‖d z‖) : a ≤ ‖d 0‖ := by
  have hi : DiffContOnCl ℂ (fun z => (d z)⁻¹) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun z hz => ((hd z hz).differentiableAt.inv (hn z hz)).differentiableWithinAt
  have hc : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖(d z)⁻¹‖ ≤ a⁻¹ := by
    rw [frontier_ball _ hr.ne']
    intro z hz
    rw [norm_inv]
    exact (inv_le_inv₀ (ha.trans_le (hb z hz)) ha).mpr (hb z hz)
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hi hc
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at he
  exact (inv_le_inv₀ (norm_pos_iff.mpr (hn 0 (mem_closedBall_self hr.le))) ha).mp he

/-- Small circle away from the other zeros.
The minimum modulus is positive on a sufficiently small circle about the origin. -/
theorem circle_lower (hU : IsOpen U) (h0 : 0 ∈ U) (hd : AnalyticOnNhd ℂ d U)
    (hn : ¬ ∀ᶠ z in 𝓝 0, d z = 0) (hr : 0 < r) :
    ∃ ρ a : ℝ, 0 < ρ ∧ ρ < r ∧ closedBall (0 : ℂ) ρ ⊆ U ∧ 0 < a ∧
      ∀ z ∈ sphere (0 : ℂ) ρ, a ≤ ‖d z‖ := by
  have hh := eventually_nhdsWithin_iff.mp
    ((hd 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_left hn)
  obtain ⟨b,hb,he⟩ := Metric.eventually_nhds_iff.mp ((hU.eventually_mem h0).and hh)
  obtain ⟨ρ,hρ,hlt⟩ := exists_between (lt_min hb hr)
  have hsub : closedBall (0 : ℂ) ρ ⊆ U :=
    fun _ hx => (he ((mem_closedBall.mp hx).trans_lt (lt_min_iff.mp hlt).1)).1
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le)
    (hd.continuousOn.norm.mono (sphere_subset_closedBall.trans hsub))
  refine ⟨ρ,‖d x‖,hρ,(lt_min_iff.mp hlt).2,hsub,norm_pos_iff.mpr ?_,fun z hz => hm hz⟩
  have heq := mem_sphere.mp hx
  exact (he (heq.trans_lt (lt_min_iff.mp hlt).1)).2 (show x ≠ 0 from
    dist_pos.mp (heq.symm ▸ hρ))

/-- Zeros under locally uniform convergence.
The boundary values stay away from zero while the value at the center tends to zero. -/
theorem circle_zero {ι : Type*} {l : Filter ι} {D : ι → ℂ → ℂ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hd : AnalyticOnNhd ℂ d U) (hz : d 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 0, d z = 0) (hD : ∀ᶠ i in l, AnalyticOnNhd ℂ (D i) U)
    (ht : TendstoLocallyUniformlyOn D d l U) (hr : 0 < r) :
    ∀ᶠ i in l, ∃ z : ℂ, ‖z‖ < r ∧ D i z = 0 := by
  obtain ⟨ρ,a,hρ,hlt,hsub,ha,hb⟩ := circle_lower hU h0 hd hn hr
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht _ hsub
    (isCompact_closedBall _ _)
  filter_upwards [hD,Metric.tendstoUniformlyOn_iff.mp hu (a/2) (by positivity)] with i hi he
  by_contra! hh
  have hn' (z : ℂ) (hz' : z ∈ closedBall 0 ρ) : D i z ≠ 0 := by
    rw [mem_closedBall,dist_zero_right] at hz'
    exact hh z (hz'.trans_lt hlt)
  have he' := he 0 (mem_closedBall_self hρ.le)
  rw [hz,dist_zero_left] at he'
  refine he'.not_ge (disk_lower hρ (by positivity) (hi.mono hsub) hn' ?_)
  intro z hz'
  have he'' := he z (sphere_subset_closedBall hz')
  have hk := norm_le_norm_add_const_of_dist_le he''.le
  linarith [hb z hz']

end
end Flows.Framework.YoungStructure.Obstruction
