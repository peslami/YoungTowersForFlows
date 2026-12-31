module

public import Flows.Anosov.Geometry.CurveSpatial

/-! # Joint regularity in initial position and time -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K η t s : ℝ} {U V : Set E} {f : E → E} {g : E → ℝ → E}
    {W : E → ℝ → E →L[ℝ] E} {x y : E}

/-- Candidate total derivative.
Combine the variational operator with the velocity along the trajectory. -/
def total (W : E →L[ℝ] E) (v : E) : E × ℝ →L[ℝ] E :=
  W.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight v

/-- Joint derivative.
Estimate the initial point variation at the displaced time and then the variation in time. -/
theorem Tube.joint (h : Tube f g U V T K η) (hw : Linearized f g U T W)
    (hx : x ∈ U) (ht : t ∈ Ioo (-T) T) :
    HasFDerivAt (Function.uncurry g) (total (W x t) (f (g x t))) (x,t) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have hc' : 0 < c/3 := by positivity
  have ht' := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  have hd := (h.curve x hx t ht').hasDerivAt hn
  have he := (hasDerivAt_iff_isLittleO.mp hd).def hc'
  have hw' := (((hw x hx).2 t ht').1.hasDerivAt hn).continuousAt
  have h₀ : ∀ᶠ s in 𝓝 t, ‖W x s - W x t‖ < c/3 := by
    simpa only [← dist_eq_norm] using hw'.eventually (ball_mem_nhds _ hc')
  have h₁ : Tendsto (fun y => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 x) |>.sub (tendsto_const_nhds (x := x))).norm
  have h₂ : Tendsto (fun y => (4*T*K*2^η)*‖y-x‖^η) (𝓝 x) (𝓝 0) := by
    simpa using (h₁.rpow_const_nhds_zero h.exponent).const_mul (4*T*K*2^η)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem (h.openU.mem_nhds hx)
      (h₂.eventually (gt_mem_nhds hc'))) (inter_mem hn (inter_mem he h₀))]
    with z hz
  rcases z with ⟨y,s⟩
  let r := ‖(y,s)-(x,t)‖
  have h₃ : ‖y-x‖ ≤ r := norm_fst_le ((y,s)-(x,t))
  have h₄ : ‖s-t‖ ≤ r := norm_snd_le ((y,s)-(x,t))
  have h₅ := h.error hw hx hz.1.1 hz.2.1
  have h₆ : ‖(W x s-W x t) (y-x)‖ ≤ c/3*r :=
    ((W x s-W x t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (le_of_lt hz.2.2.2) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h₃ hc'.le))
  calc
    _ = ‖(g y s-g x s-W x s (y-x)) + (g x s-g x t-(s-t) • f (g x t)) +
        (W x s-W x t) (y-x)‖ := by
      change ‖g y s-g x t-(W x t (y-x) + (s-t) • f (g x t))‖ = _
      rw [sub_apply]
      congr 1
      abel
    _ ≤ c/3*r + c/3*r + c/3*r := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        (h₅.trans ((mul_le_mul_of_nonneg_right (le_of_lt hz.1.2) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h₃ hc'.le)))
        (hz.2.2.1.trans (mul_le_mul_of_nonneg_left h₄ hc'.le)))) h₆)
    _ = c*r := by ring

/-- Difference of total derivatives.
Bound the two operator contributions separately. -/
theorem total_sub (W V : E →L[ℝ] E) (u v : E) :
    ‖total W u-total V v‖ ≤ ‖W-V‖ + ‖u-v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  change ‖W z.1 + z.2 • u - (V z.1 + z.2 • v)‖ ≤ _
  rw [add_sub_add_comm,← smul_sub,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (((W-V).le_opNorm z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)))
    (by rw [norm_smul,mul_comm]; exact mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _)))

/-- Time variation of trajectories.
Integrate the speed bound. -/
theorem Tube.time_gap (h : Tube f g U V T K η) (hx : x ∈ U)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    ‖g x s-g x t‖ ≤ K * ‖s-t‖ :=
  (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (h.curve x hx)
    (fun _ hu => h.speed _ (h.mem x hx _ hu)) ht hs

/-- Time variation of the linearized family.
Apply the derivative bound to the variational equation. -/
theorem Tube.linear_time (h : Tube f g U V T K η) (hw : Linearized f g U T W)
    (hx : x ∈ U) (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    ‖W x s-W x t‖ ≤ K * 2 * ‖s-t‖ :=
  (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => ((hw x hx).2 u hu).1)
    (fun u hu => ((fderiv ℝ f (g x u)).opNorm_comp_le _).trans
      (mul_le_mul (h.norm _ (h.mem x hx _ hu)) ((hw x hx).2 _ hu).2
        (norm_nonneg _) h.bound)) ht hs

/-- Joint Hölder derivative estimate.
Split a simultaneous displacement into changes of initial point and time. -/
theorem Tube.regularity [CompleteSpace E] (h : Tube f g U V T K η)
    (hη : η ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U ×ˢ Ioo (-T) T,
    DifferentiableAt ℝ (Function.uncurry g) z ∧
    ∀ w ∈ U ×ˢ Ioo (-T) T, ‖w-z‖ ≤ 1 →
      ‖fderiv ℝ (Function.uncurry g) w - fderiv ℝ (Function.uncurry g) z‖ ≤ C * ‖w-z‖^η := by
  obtain ⟨W,hw⟩ := h.linearize
  have hK := h.bound
  have hT := h.time
  let C := 4*T*K*2^η
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C + K*2 + K*(2+K),by positivity,?_⟩
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have h₁ := h.joint hw hx ht
  refine ⟨h₁.differentiableAt,?_⟩
  rintro ⟨y,s⟩ ⟨hy,hs⟩ hd
  have h₂ := h.joint hw hy hs
  let r := ‖(y,s)-(x,t)‖
  have hr : r ≤ r^η := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hd h.exponent.le hη
  have h₃ : ‖y-x‖ ≤ r := norm_fst_le ((y,s)-(x,t))
  have h₄ : ‖s-t‖ ≤ r := norm_snd_le ((y,s)-(x,t))
  have ht' := Ioo_subset_Icc_self ht
  have hs' := Ioo_subset_Icc_self hs
  rw [h₁.fderiv,h₂.fderiv]
  refine (total_sub _ _ _ _).trans ?_
  rw [add_mul,add_mul]
  apply add_le_add
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (W x s) _).trans (add_le_add
      ((h.spatial hw hx hy hs').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) h₃ h.exponent.le) hc))
      ((h.linear_time hw hx ht' hs').trans
        (mul_le_mul_of_nonneg_left (h₄.trans hr) (by positivity))))
  · rw [mul_assoc,add_mul]
    exact (h.field (h.mem _ hx _ ht') (h.mem _ hy _ hs')).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (g x s) _).trans
        (add_le_add ((h.gap hx hy hs').trans
          (mul_le_mul_of_nonneg_left (h₃.trans hr) (by norm_num)))
          ((h.time_gap hx ht' hs').trans
            (mul_le_mul_of_nonneg_left (h₄.trans hr) hK)))) hK)

end Flows.Anosov.Charts.LocalFlow
