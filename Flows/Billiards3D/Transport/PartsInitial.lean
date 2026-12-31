import Flows.Billiards3D.Transport.PartsRegular

/-! # Uniform angular bounds after the full sequence of impacts -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart
open Angular
variable {T : Table} {P : Params} {D : Set E2} {L ν C : ℝ}


/-- One null set for all impacts on a branch. -/
theorem impact_derivatives (T : Table) (P : Params) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set E2) (k : ℕ) (N : ℕ → E2 → End3) (ν : ℝ),
      IsOpen D → 0 ≤ ν → (∀ i < k, Impact T P D L (ν^(k-1-i)) (N i)) →
        ∀ᵐ u, u ∈ D → ∀ i < k, DifferentiableAt ℝ (N i) u ∧
          ‖fderiv ℝ (N i) u‖ ≤ C * ν^(k-1-i) := by
  obtain ⟨C,hc,h⟩ := impact_variation T P hL
  refine ⟨C,hc,fun D k N ν hd hν hi => ?_⟩
  have h₁ (i : Fin k) : LipschitzOnWith ⟨C * ν^(k-1-i.val),by positivity⟩ (N i) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_eq_norm,dist_eq_norm]
    exact h _ _ _ (by positivity) (hi i i.isLt) u hu v hv
  have hh := ae_all_iff.mpr fun i : Fin k =>
    (h₁ i).ae_differentiableWithinAt_of_mem (μ := volume)
  filter_upwards [hh] with u hu
  intro hx i h'
  exact ⟨(hu ⟨i,h'⟩ hx).differentiableAt (hd.mem_nhds hx),
    norm_fderiv_le_of_lipschitzOn ℝ (hd.mem_nhds hx) (h₁ ⟨i,h'⟩)⟩

/-- The initial velocity derivative in the final chart. -/
theorem initial_angular (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Plane) (g X : E2 → E2) (a u : E2) (l : ℝ),
    DifferentiableAt ℝ g (X u) → ‖fderiv ℝ g (X u)‖ ≤ L →
    DifferentiableAt ℝ X u → ‖fderiv ℝ X u‖ ≤ L →
    slope g (l • a) (X u) ∈ region →
      let Z := vertical F g a l ∘ X
      DifferentiableAt ℝ Z u ∧ ‖Z u‖ ≤ C*‖a‖ ∧ ‖fderiv ℝ Z u‖ ≤ C*‖a‖ := by
  obtain ⟨C,hC,h⟩ := variation L hL
  refine ⟨C*(1+L),by positivity,?_⟩
  intro F g X a u l hg hb hx hd hs Z
  obtain ⟨_,hm,he⟩ := h F g a (X u) l hg hb hs
  refine ⟨hm.comp u hx,?_,?_⟩
  · unfold Z
    simp only [Function.comp_apply]
    linarith only [he,norm_nonneg (fderiv ℝ (vertical F g a l) (X u)),
      mul_nonneg (mul_nonneg hC.le hL) (norm_nonneg a)]
  unfold Z
  rw [fderiv_comp u hm hx]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h₁ := (le_add_of_nonneg_left (norm_nonneg (vertical F g a l (X u)))).trans he
  exact (mul_le_mul h₁ hd (norm_nonneg _) (by positivity)).trans
    (by linarith only [mul_nonneg hC.le (norm_nonneg a)])

end Flows.Billiards3D.Front.Rotation.Chart
