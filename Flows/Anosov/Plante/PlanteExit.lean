module

public import Flows.Anosov.Plante.PlanteBranch

/-! # A criterion for staying inside a chart -/

@[expose] public section
open Set Filter Metric AffineMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {X : Type} [MetricSpace X]

/-- Continuation inside an open set.
Exclude a first exit using a closed neighborhood. -/
theorem stays {U S : Set X} (ho : IsOpen U) (hc : IsClosed S) (hs : U ⊆ S)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 1)) (h₀ : f 0 ∈ U)
    (h : ∀ t ∈ Icc (0:ℝ) 1, MapsTo f (Icc 0 t) S → f t ∈ U) :
    MapsTo f (Icc 0 1) U := by
  intro u hu
  by_contra ha
  have hF := hf.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl
  have hK := isCompact_Icc.of_isClosed_subset hF inter_subset_left
  obtain ⟨t,⟨ht,hb⟩,hm⟩ := hK.exists_isMinOn ⟨u,hu,ha⟩ continuousOn_id
  change f t ∉ U at hb
  have ht' := ht.1.lt_of_ne (by rintro e; rw [← e] at hb; exact hb h₀)
  apply hb (h t ht ?_)
  have hI : Ico 0 t ⊆ Icc (0:ℝ) 1 ∩ f ⁻¹' S := by
    intro r hr
    have hr₁ : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans ht.2⟩
    refine ⟨hr₁,hs ?_⟩
    by_contra h₂
    exact hr.2.not_ge (hm (show r ∈ Icc (0:ℝ) 1 ∩ f ⁻¹' Uᶜ from ⟨hr₁,h₂⟩))
  have hJ := closure_minimal hI (hf.preimage_isClosed_of_isClosed isClosed_Icc hc)
  rw [closure_Ico ht'.ne] at hJ
  exact fun _ hr => (hJ hr).2

/-- Confinement by a derivative bound.
Bound displacement from the initial point up to a possible exit. -/
theorem stays_chart (e : OpenPartialHomeomorph X (ℝ × ℝ)) {z : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (he : closedBall z r ⊆ e.target) {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) (h₀ : f 0 ∈ e.source ∩ e ⁻¹' ball z (r/2))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, f s ∈ e.source → e (f s) ∈ closedBall z r →
      ‖deriv (e ∘ f) s‖ ≤ r/2 ∧ DifferentiableAt ℝ (e ∘ f) s) :
    MapsTo f (Icc 0 1) (e.source ∩ e ⁻¹' ball z r) := by
  have hc := ((isCompact_closedBall z r).image_of_continuousOn
    (e.continuousOn_symm.mono he)).isClosed
  rw [e.symm_image_eq_source_inter_preimage he] at hc
  have h₁ := mem_ball.mp (show e (f 0) ∈ ball z (r/2) from h₀.2)
  apply stays (e.isOpen_inter_preimage isOpen_ball) hc
    (fun x hx => ⟨hx.1,ball_subset_closedBall hx.2⟩) hf
    ⟨h₀.1,mem_ball.mpr (h₁.trans (half_lt_self hr))⟩
  intro t ht h
  have h₂ (s : ℝ) (hs : s ∈ Icc 0 t) :=
    hd s ⟨hs.1,hs.2.trans ht.2⟩ (h hs).1 (h hs).2
  have h₃ := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h₂ s hs).2.hasDerivAt.hasDerivWithinAt)
    (fun s hs => (h₂ s hs).1) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,← dist_eq_norm] at h₃
  exact ⟨(h (right_mem_Icc.mpr ht.1)).1,mem_ball.mpr
    ((dist_triangle _ (e (f 0)) _).trans_lt ((add_lt_add_of_le_of_lt
      (h₃.trans (mul_le_of_le_one_right (half_pos hr).le ht.2)) h₁).trans_eq (add_halves r)))⟩

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
