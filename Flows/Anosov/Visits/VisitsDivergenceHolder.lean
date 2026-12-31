module

public import Flows.Anosov.Visits.VisitsLocalRate
public import Flows.Anosov.Passages.PassageLipschitz

/-! # Global regularity of the divergence -/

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

/-- Differentiability of the divergence.
Apply the local expression in each smooth chart. -/
theorem divergence_regular (h : Reference A V)
    (hd : ∀ b : Chart M, Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    (∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0) ∧
      ContMDiff I₃ 𝓘(ℝ, ℝ) 1 (divergence h) := by
  suffices hs : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0 ∧
      ContMDiffAt I₃ 𝓘(ℝ, ℝ) 1 (divergence h) p from
    ⟨fun p => (hs p).1,fun p => (hs p).2⟩
  intro p
  obtain ⟨u,w,H⟩ := A.axes_exists p
  obtain ⟨b,hp,hb,_⟩ := Flow.Normal.frame (Or.inl H)
  have ha (q) (hq : q ∈ b.source) :
      HasDerivAt (fun t => log (h.jac t q)) (local_rate A V b (b q)) 0 := by
    have h' := log_jac_derivative h hb (b.map_source hq) (hd b hb)
    rwa [b.left_inv hq] at h'
  refine ⟨(ha p hp).differentiableAt,?_⟩
  have hr := local_rate_regular h hb (b.map_source hp) (hd b hb)
  have hc := (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).of_le (m := 1) (by decide)
  apply (hr.contMDiffAt.comp p hc).congr_of_eventuallyEq
  filter_upwards [b.open_source.mem_nhds hp] with q hq
  exact (ha q hq).deriv

/-- Lipschitz bound on the manifold.
Combine the local metric estimates by compactness. -/
theorem scalar_holder (A : Flow M) {f : M → ℝ}
    (hf : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 f) : ∃ B : ℝ, Framework.HolderControl f 1 B := by
  let := A.compact
  have hl : LocallyLipschitzOn univ f := by
    intro p _
    obtain ⟨U,hp,_⟩ := Passage.Box.around A p
    obtain ⟨C,hC,h⟩ := U.scalar hf.contMDiffOn
    have hs : U.core ⊆ U.outerBox := fun _ hy => ⟨hy.1,Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show U.r ≤ 2*U.r by linarith [U.pos]) hy.2)⟩
    refine ⟨⟨C,hC⟩,U.core,mem_nhdsWithin_of_mem_nhds (U.open_core.mem_nhds hp),?_⟩
    exact LipschitzOnWith.of_dist_le_mul fun y hy z hz => h _ (hs hy) _ (hs hz)
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_univ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max B K, K.coe_nonneg.trans (le_max_right _ _), fun x =>
    (hB x trivial).trans (le_max_left _ _), ?_⟩
  intro x y
  rw [Real.rpow_one,← dist_eq_norm]
  exact (hK.dist_le_mul x trivial y trivial).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Hölder control of divergence.
Obtain one global bound with exponent one. -/
theorem divergence_holder (h : Reference A V)
    (hd : ∀ b : Chart M, Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    (∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0) ∧
      ∃ B : ℝ, Framework.HolderControl (divergence h) 1 B := by
  obtain ⟨h₁,h₂⟩ := divergence_regular h hd
  exact ⟨h₁,scalar_holder A h₂⟩

end Flows.Anosov.Visits
