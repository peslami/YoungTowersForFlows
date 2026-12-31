module

public import Flows.Anosov.Equilibrium.AppendixSharpAmbient

/-! # Local chord comparison for regular unstable segments -/

@[expose] public section
open Set Manifold Real Metric Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {f : M → ℝ} {γ : ℝ → M} {x y : ℝ}

/-- A lower bound along a segment.
Compare the increment of the scalar coordinate with the signed arclength
at the intermediate parameter furnished by Cauchy's theorem. -/
theorem UnstableSegment.sharp_lower_at {l : ℝ} (h : A.UnstableSegment γ x y)
    (hf : ∀ z ∈ Icc x y, ContMDiffAt I₃ I₁ 1 f (γ z))
    (hl : ∀ z ∈ Icc x y, ∀ w ∈ A.unstable (γ z),
      l * A.len (γ z) w ≤ @abs ℝ _ _ (mfderiv I₃ I₁ f (γ z) w)) :
    l * A.arcCoord γ x y ≤ dist (f (γ x)) (f (γ y)) := by
  let v : ℝ → ℝ := fun z => mfderiv I₃ I₁ f (γ z) (mfderiv I₁ I₃ γ z 1)
  have hd (z) (hz : z ∈ Icc x y) : HasDerivAt (f ∘ γ) (v z) z := by
    have he := (hf z hz).mdifferentiableAt one_ne_zero
    have hg := (h.smooth z hz).mdifferentiableAt one_ne_zero
    have ha := mfderiv_comp_apply z he hg 1
    rw [mfderiv_eq_fderiv] at ha
    have hh := (mdifferentiableAt_iff_differentiableAt.mp
      (he.comp z hg)).hasFDerivAt.hasDerivAt
    change fderiv ℝ (f ∘ γ) z 1 = v z at ha
    rw [ha] at hh
    exact hh
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    _ (A.arcSpeed γ) h.lt h.coord_continuous (fun _ hw => h.coord_deriv hw)
    (f ∘ γ) v (fun _ hw => (hd _ hw).continuousAt.continuousWithinAt)
      (fun _ hw => hd _ (Ioo_subset_Icc_self hw))
  have hi := Ioo_subset_Icc_self hz
  have hp := h.positive _ hi
  have hq := sub_pos.mpr (h.coord_strict (left_mem_Icc.mpr h.lt.le)
    (right_mem_Icc.mpr h.lt.le) h.lt)
  have hv : l * A.arcSpeed γ z ≤ |v z| := hl z hi _ (h.tangent _ hi)
  have he' := congrArg abs he
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos hq] at he'
  have hz₀ : A.arcCoord γ x x = 0 := by simp [arcCoord]
  rw [hz₀,sub_zero] at he' hq
  rw [dist_comm,Real.dist_eq]
  apply le_of_mul_le_mul_right _ hp
  simp only [Function.comp_apply] at he'
  rw [mul_assoc,he',mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv hq.le

/-- Length for the fixed comparison. -/
theorem UnstableSegment.sharp_lower (h : A.UnstableSegment γ x y)
    (hf : ∀ z ∈ Icc x y, ContMDiffAt I₃ I₁ 1 f (γ z))
    (hl : ∀ z ∈ Icc x y, ∀ w ∈ A.unstable (γ z),
      4/5 * A.len (γ z) w ≤ @abs ℝ _ _ (mfderiv I₃ I₁ f (γ z) w)) :
    4/5 * A.arcCoord γ x y ≤ dist (f (γ x)) (f (γ y)) :=
  h.sharp_lower_at hf hl

/-- Short unstable arcs.
Both endpoints lie in the domain of a single scalar comparison. -/
theorem Adapted.local_chord_at {k : ℝ} (hk : 1 < k) {b : Chart M} (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ r > 0, ∀ γ x y, A.UnstableSegment γ x y → MapsTo γ (Icc x y) (ball p r) →
      A.arcCoord γ x y ≤ k * dist (γ x) (γ y) := by
  have hc : ContinuousAt (fun c : ℝ => c^3) 1 := by fun_prop
  have ha : ∀ᶠ c in 𝓝[>] (1:ℝ), c^3 < k :=
    (hc.eventually (gt_mem_nhds (by simpa using hk))).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc₃,hc₂,hc₁⟩ := (ha.and ((gt_mem_nhds (by norm_num : (1:ℝ) < 2) :
    ∀ᶠ c in 𝓝 (1:ℝ), c < 2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  change 1 < c at hc₁
  have hc₀ := zero_lt_one.trans hc₁
  obtain ⟨f,h⟩ := hb.sharp_label_at (inv_lt_one_of_one_lt₀ hc₁) hc₁ hp
  have hl := Heights.near_bound_at A hc₁ hc₂.le (f := f) hc₀.le
    (h.mono fun _ hu => hu.1) (by
      filter_upwards [h] with q hq
      intro w
      rw [norm_tangentSpace_vectorSpace,Real.norm_eq_abs]
      exact hq.2.1 w)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d,hd,hq⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro γ x y hg hi
  have hh := hi.mono_right (ball_subset_ball (min_le_left _ _))
  have hm := hi.mono_right (ball_subset_ball (min_le_right _ _))
  have hv := hg.sharp_lower_at (f := f) (fun z hz => (hs (hh hz)).1) (fun z hz => (hs (hh hz)).2.2)
  have hu : dist (f (γ x)) (f (γ y)) ≤ c*c*dist (γ x) (γ y) :=
    @hq (γ x,γ y) (by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (hm (left_mem_Icc.mpr hg.lt.le)) (hm (right_mem_Icc.mpr hg.lt.le)))
  refine ((inv_mul_le_iff₀ hc₀).mp (hv.trans hu)).trans ?_
  rw [← mul_assoc,← pow_two,← pow_succ']
  exact mul_le_mul_of_nonneg_right hc₃.le dist_nonneg

/-- Short unstable arcs with factor two. -/
theorem Adapted.local_chord {b : Chart M} (hb : A.Adapted b) (hp : p ∈ b.source) :
    ∃ r > 0, ∀ γ x y, A.UnstableSegment γ x y → MapsTo γ (Icc x y) (ball p r) →
      A.arcCoord γ x y ≤ 2 * dist (γ x) (γ y) :=
  hb.local_chord_at (by norm_num) hp

end Flows.Anosov.Flow
