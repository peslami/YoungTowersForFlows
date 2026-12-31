module

public import Flows.Anosov.Sections.SectionArcDistance

/-! # Expansion rates on unstable arcs -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {γ : ℝ → M} {a b x y : ℝ}

/-- A common lower expansion rate at every nonnegative real time. -/
theorem forward_rate (A : Flow M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ p, K * exp (c*t) ≤ A.un t p := by
  obtain ⟨C,c,hC,hc,h⟩ := A.hyperbolic
  refine ⟨C⁻¹,c,by positivity,hc,fun t ht p => ?_⟩
  exact A.expansion_lower A.unstable_line (fun s x v => (A.invariant s x v).2.mp)
    t p hC (A.factor_upper A.unstable_line _ _ _ (h t ht _).2)

/-- A uniform upper bound for finitely many times.
The constant may depend on the number and width of the windows. -/
theorem window_upper (A : Flow M) (h : ℝ) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j : Fin (n+1), ∀ p, A.un (j.val*h) p ≤ D := by
  let := A.compact
  let := A.connected
  have hh (j : Fin (n+1)) : ∃ p, ∀ q, A.un (j.val*h) q ≤ A.un (j.val*h) p := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (A.factor_continuous A.unstable_line (j.val*h)).continuousOn
    exact ⟨p,fun q => hp (mem_univ q)⟩
  choose p hp using hh
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (n+1) => A.un (i.val*h) (p i)) Finset.univ_nonempty
  exact ⟨_,A.factor_pos A.unstable_line _ _,fun i q => (hp i q).trans (hj i (Finset.mem_univ i))⟩

namespace UnstableSegment

/-- Total length after transport. -/
theorem total (h : A.UnstableSegment γ a b) (t : ℝ) :
    ∃ z ∈ Ioo a b, A.arcCoord (A.act t ∘ γ) a b = A.un t (γ z) * A.arcCoord γ a b := by
  obtain ⟨z,hz,he⟩ := h.coord_ratio t (left_mem_Icc.mpr h.lt.le)
    (right_mem_Icc.mpr h.lt.le) h.lt
  exact ⟨z,hz,by simpa only [arcCoord,intervalIntegral.integral_same,sub_zero,un] using he⟩

/-- All point separations are bounded by the total length. -/
theorem diameter_le (h : A.UnstableSegment γ a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (γ x) (γ y) ≤ A.arcCoord γ a b := by
  have hh {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (γ s) (γ t) ≤ A.arcCoord γ a b := by
    have hl := h.coord_strict.monotoneOn (left_mem_Icc.mpr h.lt.le) hs hs.1
    have hu := h.coord_strict.monotoneOn ht (right_mem_Icc.mpr h.lt.le) ht.2
    rw [show A.arcCoord γ a a = 0 by simp [arcCoord]] at hl
    exact (h.dist_le hs ht hst).trans ((sub_le_self _ hl).trans hu)
  rcases le_total x y with he|he
  · exact hh hx hy he
  rw [dist_comm]
  exact hh hy hx he

end UnstableSegment
end Flows.Anosov.Flow
