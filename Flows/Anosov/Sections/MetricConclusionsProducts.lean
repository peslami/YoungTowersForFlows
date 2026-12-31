module

public import Flows.Anosov.Sections.MetricConclusions

/-! # The same strong product in both Riemannian metrics -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ ν σ : Measure M} {φ : M → ℝ} {P : ℝ}

namespace AdaptedMetric
variable (G : A.AdaptedMetric) {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}

omit [BorelSpace M] in
/-- Metric change in the product formula.
Shrink the width threshold in each chart so that the short-lift bound
also holds for the adapted metric. The chart, the two label intervals,
the normalization and both coordinate measures then stay fixed. -/
theorem local_products (h : @LocalProducts M G.space _ _ G.model μ φ P L) :
    LocalProducts A μ φ P L := by
  obtain ⟨C,hC,k⟩ := G.comparable_dist
  obtain ⟨c,α,K,hc,hφ,hα,g⟩ := h
  refine ⟨c,α,K*C^α,hc,change_bound G.space _ hC (fun x y => (k x y).1) hα.1 hφ,hα,?_⟩
  intro b hb hz
  obtain ⟨δ,hd,hh⟩ := g b hb hz
  obtain ⟨⟨ρ,ε,_,hρ,_,_,_,he,hN,_⟩⟩ :=
    @Heights.neighborhood M G.space _ G.model b 0 1 hb hz one_pos
  obtain ⟨d,hd',hsides⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (@Heights.lift_near M G.space _ G.model b hb hz)
  refine ⟨min δ (min ρ d),lt_min hd (lt_min hρ hd'),?_⟩
  rintro ⟨⟨b',_,r,hr,ho,_⟩,hu,_⟩ h' hs
  change b' = b at h'
  subst b'
  change 2*r < min δ (min ρ d) at hs
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hs₂
  let V : @Passage.Box M G.space _ G.model := by
    letI := G.space
    refine ⟨⟨b,hb,r,hr,ho,fun _ hx => hsides (Metric.closedBall_subset_closedBall h₃.le hx)⟩,hu,?_⟩
    intro x hx y hy
    obtain ⟨hi,hj⟩ := hN x (Metric.closedBall_subset_ball h₂ hx)
      y (Metric.closedBall_subset_ball h₂ hy)
    exact ⟨hi,hj.trans_le (by linarith)⟩
  obtain ⟨ν,σ,hν,hσ,hp,hi,hj,hl⟩ := hh V rfl hs₁
  exact ⟨ν,σ,hν,hσ,hp,hi,hj,hl⟩

end AdaptedMetric
end Flows.Anosov.Flow
