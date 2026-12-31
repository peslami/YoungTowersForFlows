module

public import Flows.Anosov.Scales.ScalesCenteredExpansion
public import Flows.Anosov.Scales.ScalesBand

/-! # Tracking a centered interval -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Centered band.
Use the same stable endpoints and prescribed unstable center at all sufficiently late times. -/
theorem centered_passage (P : Parameters A) :
    ∃ σ l : ℝ, 0 < σ ∧ 0 < l ∧ ∀ U ∈ P.s, ∀ x ∈ ball (0:ℝ) U.r,
      ∀ y c d : ℝ, c < d → y ∈ Icc c d → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc c d ⊆ ball y σ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ Q : Band P n l,
        Q.U = U ∧ Q.c = c ∧ Q.d = d ∧ Q.a+Q.b = 2*x ∧ Icc Q.a Q.b ⊆ ball x ε := by
  obtain ⟨δ,r,C,hδ,hr,hC,h⟩ := tracked_width P zero_lt_one
  obtain ⟨ρ,hρ,hs⟩ := short_rectangles P.s P.nonempty P.radius
  refine ⟨min δ ρ,r/C,lt_min hδ hρ,div_pos hr hC,?_⟩
  intro U hu x hx y c d hcd hy hJ hj ε hε
  obtain ⟨f,hf,hf'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
  let D := min (min f ε) (min δ ρ) / 2
  have hD : 0 < D := half_pos (lt_min (lt_min hf hε) (lt_min hδ hρ))
  have hi : Icc (x-D) (x+D) ⊆ ball x (min (min f ε) (min δ ρ)) := by
    intro v hv
    rw [mem_ball,Real.dist_eq, abs_lt]
    unfold D at *
    constructor <;> linarith [hv.1,hv.2]
  have ha := hi.trans (ball_subset_ball (min_le_left _ _))
  have hb := hi.trans (ball_subset_ball (min_le_right _ _))
  have hinner := ha.trans ((ball_subset_ball (min_le_left _ _)).trans hf')
  have he := hs U hu x y _ _ _ ⟨sub_le_self _ hD.le,le_add_of_nonneg_right hD.le⟩ hy
    hinner hJ (hb.trans (ball_subset_ball (min_le_right _ _)))
    (hj.trans (ball_subset_ball (min_le_right _ _)))
  filter_upwards [centered_expansion A hD hr (continuous_arc he)] with n hn
  obtain ⟨e,h₁,h₂,h₃⟩ := hn
  have hu' : Icc (x-e) (x+e) ⊆ Icc (x-D) (x+D) :=
    Icc_subset_Icc (by linarith [h₁.2]) (by linarith [h₁.2])
  have hw : x-e < x+e := by linarith [h₁.1]
  obtain ⟨B,S,hS,hI,hJ',_,_,hL,_⟩ := h U hu x y _ _ _
    ⟨sub_le_self _ h₁.1.le,le_add_of_nonneg_right h₁.1.le⟩ hy (hu'.trans hinner) hJ
    (hu'.trans (hb.trans (ball_subset_ball (min_le_left _ _))))
    (hj.trans (ball_subset_ball (min_le_left _ _))) hw n r hr h₂ h₃
  exact ⟨⟨U,B,S,hS,x-e,x+e,c,d,hw,hcd,hI,hJ'.ge,hu'.trans hinner,hJ,hL.final⟩,
    rfl,rfl,rfl,by dsimp; ring,hu'.trans (ha.trans (ball_subset_ball (min_le_right _ _)))⟩

end Flows.Anosov.Scales
