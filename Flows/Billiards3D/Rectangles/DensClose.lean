import Flows.Billiards3D.Rectangles.DensApprox

/-! # DensClose -/

open MeasureTheory Set Filter Classical
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n m l : ℕ} {x u : X} (F : P.Family μ ν H r)

/-- The same prefix bound holds at every past and at
any two approximation depths beyond the prefix. -/
theorem close (hr : 0 ≤ r n) (he : P.key n x = P.key n u)
    (hm : n ≤ m) (hl : n ≤ l) (y : Y) :
    |F.approx m (x,y)-F.approx l (u,y)| ≤ 2*r n := by
  have h₀ : 0 ≤ 2*r n := by positivity
  by_cases hy : y ∈ F.pasts
  · simp only [approx,ite_eq_left hy]
    by_cases hx : P.live μ x n
    · have hu : P.live μ u n := by unfold live at hx ⊢; rwa [← he]
      have h₁ : P.key n (F.point x m) = P.key n x := retained hx hm F.valid F.x₀
      have h₂ : P.key n (F.point u l) = P.key n u := retained hu hl F.valid F.x₀
      refine F.bound y hy _ (P.chosen_mem _ _ _ _ _) _ (P.chosen_mem _ _ _ _ _) n
        (h₁.trans (he.trans h₂.symm)) ?_
      change P.live μ (F.point x m) n
      unfold live
      rw [h₁]
      exact hx
    rw [F.agree_null he hx hm hl,sub_self,abs_zero]
    exact h₀
  simp only [approx,ite_eq_right hy,sub_self,abs_zero]
  exact h₀

/-- The approximating densities converge at every
point of the full product, including the null cells. -/
theorem converges (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0)) (p : X × Y) :
    ∃ v, Tendsto (fun n => F.approx n p) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h := ht.const_mul 2
  rw [mul_zero] at h
  obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨k,fun m hm l hl => ?_⟩
  rw [Real.dist_eq]
  exact (F.close (x := p.1) (u := p.1) (hr k) rfl hm hl p.2).trans_lt hk

end Flows.Billiards3D.Section.Density.Prefix.Family
