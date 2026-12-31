module

public import Flows.Anosov.Geometry.HeightsBalance
public import Flows.Anosov.Geometry.HeightsScale

/-! # Metric bounds for the inverse chart -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {x : Coordinates}

/-- Derivative near a coordinate point.
Bound the derivative of the inverse chart on a neighborhood. -/
theorem chart_derivative (hb : A.Adapted b) (hx : x ∈ b.target) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y ∈ ball x r, y ∈ b.target ∧
      ∀ v : Coordinates, A.len (b.symm y) (mfderiv Iᶜ I₃ b.symm y v) ≤ C * ‖v‖ := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (Plante.chart_speed hb hx)
  obtain ⟨s,hs,h'⟩ := Metric.mem_nhds_iff.mp (b.open_target.mem_nhds hx)
  refine ⟨2/r,min r s,by positivity,lt_min hr hs,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hy)
  refine ⟨h' h₂,?_⟩
  apply stretch hr (fun v : Coordinates => A.len (b.symm y) (mfderiv Iᶜ I₃ b.symm y v))
  · let := A.metric
    have h₀ : mfderiv Iᶜ I₃ b.symm y (0:Coordinates) = 0 := map_zero _
    simp [len,h₀]
  · intro t ht v
    have he : mfderiv Iᶜ I₃ b.symm y (t • v) = t • mfderiv Iᶜ I₃ b.symm y v :=
      map_smul _ _ _
    rw [he,A.len_smul,abs_of_pos ht]
  intro v hv
  exact @h (y,v) (by rw [mem_ball,Prod.dist_eq,dist_zero_right]; exact max_lt h₁ hv)

/-- Local Lipschitz bound.
Estimate length along a straight coordinate segment. -/
theorem chart_bound (hb : A.Adapted b) (hx : x ∈ b.target) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (b.symm y) (b.symm z) ≤ C * dist y z := by
  obtain ⟨C,r,hC,hr,h⟩ := chart_derivative hb hx
  refine ⟨C,r,hC,hr,?_⟩
  intro y hy z hz
  let g (t : ℝ) := (1-t) • y + t • z
  have hg : MapsTo g (Icc 0 1) (ball x r) := by
    intro t ht
    exact convex_ball x r hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hc : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hh := hb.2.2.1.comp hc.contDiffOn.contMDiffOn (fun t ht => (h _ (hg ht)).1)
  have h₀ : (b.symm ∘ g) 0 = b.symm y := by simp [g]
  have h₁ : (b.symm ∘ g) 1 = b.symm z := by simp [g]
  rw [← h₀,← h₁]
  apply Plante.speed A hh (by positivity)
  intro t ht
  have hd : HasDerivAt g (z-y) t := by
    have hu := (((hasDerivAt_id' t).const_sub 1).smul_const y).add
      ((hasDerivAt_id' t).smul_const z)
    simpa only [g,neg_smul,one_smul,neg_add_eq_sub] using! hu
  have hv := hd.hasFDerivAt
  obtain ⟨h₁,h₂⟩ := h _ (hg (Ioo_subset_Icc_self ht))
  have he := mfderiv_comp_apply t (hb.back h₁)
    (mdifferentiableAt_iff_differentiableAt.mpr hv.differentiableAt) 1
  rw [mfderiv_eq_fderiv,hv.fderiv] at he
  rw [he,dist_comm,dist_eq_norm]
  change A.len _ (mfderiv Iᶜ I₃ b.symm (g t) ((1:ℝ) • (z-y))) ≤ _
  rw [one_smul]
  exact h₂ _

end Flows.Anosov.Flow.Heights
