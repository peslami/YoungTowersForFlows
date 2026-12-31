module

public import Flows.Anosov.Visits.VisitsSmoothJac

/-! # Local formula for divergence -/

@[expose] public section
open Set Filter Manifold Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {V : Volume M} {x : Coordinates}

local notation "EndC" => Coordinates →L[ℝ] Coordinates

/-- Logarithmic volume factor.
Combine the determinant and the density. -/
def log_change (V : Volume M) (b : Chart M) (w : Coordinates × (EndC)) : ℝ :=
  log (w.2.det * chartDensity V b w.1)

/-- Local rate of volume change.
Apply the derivative to the velocity and its spatial derivative. -/
def local_rate (A : Flow M) (V : Volume M) (b : Chart M) (x : Coordinates) : ℝ :=
  fderiv ℝ (log_change V b) (x,ContinuousLinearMap.id ℝ Coordinates)
    (velocity A b x,fderiv ℝ (velocity A b) x)

/-- Regularity of the logarithmic factor.
Work near the identity endomorphism and a positive density. -/
theorem log_change_regular (h : Reference A V) (hb : Smooth b) (hx : x ∈ b.target)
    (hd : ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    ContDiffAt ℝ 2 (log_change V b) (x,ContinuousLinearMap.id ℝ Coordinates) := by
  have hr := hd.contDiffAt (b.open_target.mem_nhds hx)
  unfold log_change
  apply ContDiffAt.log
  · have hρ := ContDiffAt.comp (f := @Prod.fst Coordinates (EndC))
      (g := chartDensity V b) (x,ContinuousLinearMap.id ℝ Coordinates) hr contDiffAt_fst
    exact (smooth_det.contDiffAt.comp _ contDiffAt_snd).mul hρ
  exact mul_ne_zero (show (ContinuousLinearMap.id ℝ Coordinates).det ≠ 0 from
    by change LinearMap.det (LinearMap.id : Module.End ℝ Coordinates) ≠ 0; simp)
    (smooth_density_pos h hb hx).ne'

/-- Regularity of the local rate.
Use two derivatives of the chart density. -/
theorem local_rate_regular (h : Reference A V) (hb : Smooth b) (hx : x ∈ b.target)
    (hd : ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    ContDiffAt ℝ 1 (local_rate A V b) x := by
  have hl := log_change_regular h hb hx hd
  have hv := velocity_regular A hb hx
  exact ((hl.fderiv_right (m := 1) le_rfl).comp x
    (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
    ((hv.of_le (by decide)).prodMk (hv.fderiv_right le_rfl))

/-- Logarithmic derivative in coordinates.
Identify the derivative at zero with the local rate. -/
theorem log_jac_derivative (h : Reference A V) (hb : Smooth b) (hx : x ∈ b.target)
    (hd : ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    HasDerivAt (fun t => log (h.jac t (b.symm x))) (local_rate A V b x) 0 := by
  let g := trajectory A b
  let w := fun t => (g x t,fderiv ℝ (fun y => g y t) x)
  have hg := trajectories A hb hx
  obtain ⟨h₀,hs⟩ := spatial_rate hg (velocity_regular A hb hx)
  have hv : HasDerivAt (g x) (velocity A b x) 0 := by
    have h' := hg.2.self_of_nhds.2
    rw [show trajectory A b x 0 = x by rw [trajectory,A.zero,b.right_inv hx]] at h'
    exact h'
  have hw : HasDerivAt w (velocity A b x,fderiv ℝ (velocity A b) x) 0 := hv.prodMk hs
  have hw₀ : w 0 = (x,ContinuousLinearMap.id ℝ Coordinates) :=
    Prod.ext hg.2.self_of_nhds.1 h₀
  have hr := log_change_regular h hb hx hd
  rw [← hw₀] at hr
  have h' := (hr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hw
  rw [hw₀] at h'
  apply (h'.sub_const (log (chartDensity V b x))).congr_of_eventuallyEq
  have ht : A.act 0 (b.symm x) ∈ b.source := by rw [A.zero]; exact b.map_target hx
  filter_upwards [(A.trajectories (b.symm x) 0).continuousAt
    (b.open_source.mem_nhds ht)] with t ht'
  change log (h.jac t (b.symm x)) =
    log ((w t).2.det * chartDensity V b (g x t)) - log (chartDensity V b x)
  rw [eq_sub_iff_add_eq,← log_mul (h.jac_pos _ _).ne' (smooth_density_pos h hb hx).ne',
    smooth_jac h hb hx ht']
  have hp : 0 < chartDensity V b (g x t) := smooth_density_pos h hb (b.map_source ht')
  rw [← log_abs ((w t).2.det * chartDensity V b (g x t)),abs_mul,abs_of_pos hp]

end Flows.Anosov.Visits
