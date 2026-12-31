import Flows.Billiards3D.Transport.PartsCommon

/-! # Uniform tangential coefficients on incoming charts -/

open Billiard3D MeasureTheory Set Filter
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Angular
open Reflection

/-- One exceptional set for the full table and all lifts. -/
theorem tangent_table (T : Table) (P : Params) (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Set E2) (q p : E2 → E3) (K : E2 → End3),
      IsOpen D → LipschitzOnWith L q D → LipschitzOnWith L p D → LipschitzOnWith L K D →
      ∀ᵐ u ∂volume, u ∈ D → ∀ (i : Fin T.k) (o : E3) (j : Hit o (T.radius i) (q u,p u)),
      ⟪p u,j.normal⟫ < 0 → ‖p u‖ = 1 → j.τ ∈ Icc P.sf P.τmax →
      ‖K u‖ ≤ P.Z → (∀ v, 0 ≤ ⟪v,K u v⟫) →
      let b := coefficient (T.radius i)⁻¹ ∘ incoming q p K o (T.radius i) P.sf
      (∀ w, b u w = tangent (T.radius i)⁻¹ j.normal (p u) j.τ P.sf (K u) w) ∧
        DifferentiableAt ℝ b u ∧ ‖b u‖ ≤ C ∧ ‖fderiv ℝ b u‖ ≤ C / (-⟪p u,j.normal⟫) := by
  choose A _ ha using fun i => tangent_ae P (T.radius_pos i) L
  choose B _ hb using fun i => compact_bound (f := coefficient (T.radius i)⁻¹)
    (compact P) (fun _ hx => (smooth_coefficient (inv_pos.mpr (T.radius_pos i)) hx).of_le (by simp))
  obtain ⟨a,hA⟩ := (Set.finite_range A).bddAbove
  obtain ⟨b,hB⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 0 (max a b),le_max_left _ _,?_⟩
  intro D q p K hd hq hp hk
  filter_upwards [eventually_all.mpr (fun i => ha i D q p K hd hq hp hk)] with u h
  intro hu i o j hi hv ht hm hK
  obtain ⟨he,hdiff,hbound⟩ := h i hu o j hi hv ht hm hK
  refine ⟨he,hdiff,?_,hbound.trans (div_le_div_of_nonneg_right ?_ (neg_pos.mpr hi).le)⟩
  · have eq : incoming q p K o (T.radius i) P.sf u = ray P j (K u) := by
      have hr := T.radius_pos i
      unfold incoming ray Hit.normal Hit.point
      rw [j.τ_eq_colTime hr (j.colDisc_pos hr hi).2]
    rw [Function.comp_apply,eq]
    exact (hb i _ (ray_mem j (T.radius_pos i) hv ht hm hK)).1.trans
      ((hB (Set.mem_range_self i)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hA (Set.mem_range_self i)).trans ((le_max_left _ _).trans (le_max_right _ _))

end Flows.Billiards3D.Front.Angular
