module

public import Flows.Anosov.Geometry.ChartLimit
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differential estimates on a short interval about zero -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Flows.Anosov.Charts.LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K δ t : ℝ} {g d : ℝ → E}

/-- Initial time.
The symmetric closed interval contains zero. -/
theorem zero_mem (hT : 0 ≤ T) : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩

/-- Short interval estimate.
Absorb the maximum of the norm using the product of duration and coefficient bound. -/
theorem short (hT : 0 ≤ T) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hs : K*T ≤ 1/2)
    (hg : ∀ s ∈ Icc (-T) T, HasDerivWithinAt g (d s) (Icc (-T) T) s)
    (hd : ∀ s ∈ Icc (-T) T, ‖d s‖ ≤ K * ‖g s‖ + δ)
    (ht : t ∈ Icc (-T) T) : ‖g t‖ ≤ 2 * (‖g 0‖ + δ*T) := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (HasDerivWithinAt.continuousOn hg).norm
  have he : ‖g u - g 0‖ ≤ (K * ‖g u‖ + δ) * T := by
    have hu' : ‖u-0‖ ≤ T := by rw [sub_zero,Real.norm_eq_abs,abs_le]; exact hu
    exact ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun z hz => (hd z hz).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (hm hz) hK) _)) (zero_mem hT) hu).trans
      (mul_le_mul_of_nonneg_left hu' (by positivity))
  exact (show ‖g t‖ ≤ ‖g u‖ from hm ht).trans (by
    linarith [norm_le_norm_sub_add (g u) (g 0),
      mul_le_mul_of_nonneg_right hs (norm_nonneg (g u))])

variable {A : ℝ → E →L[ℝ] E}

/-- Variational equation.
Solve the linear operator equation with initial value the identity. -/
theorem variational [CompleteSpace E] (hT : 0 ≤ T) (hK : 0 ≤ K) (hs : K*T ≤ 1/2)
    (hc : ContinuousOn A (Icc (-T) T)) (ha : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K) :
    ∃ W : ℝ → E →L[ℝ] E, W 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ s ∈ Icc (-T) T,
        HasDerivWithinAt W ((A s).comp (W s)) (Icc (-T) T) s ∧ ‖W s‖ ≤ 2 := by
  let I := ContinuousLinearMap.id ℝ E
  have hi : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  let a : ℝ≥0 := ⟨K,hK⟩
  let t₀ : Icc (-T) T := ⟨0,zero_mem hT⟩
  let f := fun s (L : E →L[ℝ] E) => (A s).comp L
  have h : IsPicardLindelof f t₀ I 1 0 ⟨2*K,by positivity⟩ a := by
    constructor
    · intro s hs
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro L _ M _
      rw [dist_eq_norm,dist_eq_norm]
      unfold f
      rw [← ContinuousLinearMap.comp_sub]
      exact ((A s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right
        (ha _ hs) (norm_nonneg _))
    · intro L _
      exact hc.clm_comp continuousOn_const
    · intro s hs L hL
      have hl := (norm_le_norm_sub_add L I).trans (add_le_add
        (mem_closedBall_iff_norm.mp hL) hi)
      exact ((A s).opNorm_comp_le L).trans ((mul_le_mul (ha _ hs) hl
        (norm_nonneg _) hK).trans (by simp; change K*(1+1) ≤ 2*K; linarith))
    · simp [t₀]
      change 2*K*T ≤ 1
      linarith
  obtain ⟨W,hw,hW⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (mem_closedBall_self (by simp))
  refine ⟨W,hw,fun s hs' => ⟨hW s hs',?_⟩⟩
  have he := short hT hK (le_refl 0) hs hW
    (fun y hy => ((A y).opNorm_comp_le _).trans (by
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (ha _ hy) (norm_nonneg _))) hs'
  rw [show W 0 = I from hw] at he
  linarith

end Flows.Anosov.Charts.LocalFlow
