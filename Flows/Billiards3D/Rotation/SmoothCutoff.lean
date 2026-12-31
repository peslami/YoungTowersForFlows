import Flows.Billiards3D.Rotation.SmoothChart

/-! # Cutoffs locally constant along free flights -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Separation from the transition annulus.
The chart need only be injective in a neighborhood of the given state. -/
theorem separate (hk : IsCompact K) {x : J} (hx : x ∈ K) {r : ℝ} (hr : 0 < r)
    (hi : InjOn (chart x.2) (K ∩ ball x r)) :
    ∃ d > 0, ∀ y ∈ K, r/4 ≤ dist y x → dist y x ≤ r/2 →
      d ≤ dist (chart x.2 y) (chart x.2 x) := by
  let S := (K ∩ closedBall x (r/2)) \ ball x (r/4)
  have hc : IsCompact S := (hk.inter_right isClosed_closedBall).diff isOpen_ball
  have hn : chart x.2 x ∈ (chart x.2 '' S)ᶜ := by
    rintro ⟨y,⟨⟨hy,h₁⟩,h₂⟩,he⟩
    have e := hi ⟨hy,(closedBall_subset_ball (by linarith : r/2 < r)) h₁⟩
      ⟨hx,mem_ball_self hr⟩ he
    exact h₂ (by rw [e];exact mem_ball_self (by positivity))
  obtain ⟨d,hd,hs⟩ := isOpen_iff.mp
    (hc.image (smooth_chart x.2).continuous).isClosed.isOpen_compl _ hn
  refine ⟨d,hd,fun y hy hu hv => le_of_not_gt fun he => ?_⟩
  exact hs (mem_ball.mpr he) ⟨y,⟨⟨hy,hv⟩,not_lt.mpr hu⟩,rfl⟩

/-- Local cutoff.
The outer bump confines the support in space and time. On its transition
annulus the inner bump vanishes on the compact set. -/
theorem cutoff (hk : IsCompact K) {x : J} (hx : x ∈ K) {r : ℝ} (hr : 0 < r)
    (hi : InjOn (chart x.2) (K ∩ ball x r)) :
    ∃ b : J → ℝ, ContDiff ℝ 1 b ∧ HasCompactSupport b ∧ (∀ y, b y ∈ Icc (0:ℝ) 1) ∧
      (∀ᶠ y in 𝓝 x, b y = 1) ∧ (∀ y, b y ≠ 0 → y ∈ ball x r) ∧
      ∀ y ∈ K, FlatAt b y := by
  obtain ⟨d,hd,hs⟩ := separate hk hx hr hi
  let u : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let v : ContDiffBump (chart x.2 x) := ⟨d/2,d,by positivity,by linarith⟩
  let w := v ∘ chart x.2
  have hu : ContDiff ℝ 1 (u : J → ℝ) := u.contDiff
  have hv : ContDiff ℝ 1 (v : X → ℝ) := v.contDiff
  have hw : ContDiff ℝ 1 w := hv.comp (smooth_chart _)
  have hn (y : J) : 0 ≤ u y * w y := mul_nonneg u.nonneg v.nonneg
  have hm (y : J) (hy : u y * w y ≠ 0) : dist y x < r/2 :=
    lt_of_not_ge fun h => hy (by rw [u.zero_of_le_dist h,zero_mul])
  refine ⟨fun y => u y * w y,hu.mul hw,u.hasCompactSupport.mul_right,
    fun y => ⟨hn y,(mul_le_of_le_one_right u.nonneg v.le_one).trans u.le_one⟩,?_,
    fun y hy => mem_ball.mpr ((hm y hy).trans (by linarith)),?_⟩
  · filter_upwards [ball_mem_nhds x u.rIn_pos, (smooth_chart x.2).continuous.continuousAt
      (ball_mem_nhds (chart x.2 x) v.rIn_pos)] with y hy hz
    rw [u.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
    exact v.one_of_mem_closedBall (ball_subset_closedBall hz)
  intro y hy
  by_cases h : u y * w y = 0
  · have hc : IsLocalMin (fun y => u y * w y) y :=
      .of_forall fun z => h.trans_le (hn z)
    rw [FlatAt,hc.fderiv_eq_zero]
    rfl
  have he : u y = 1 := by
    apply u.one_of_mem_closedBall
    exact le_of_not_gt fun hz => h (mul_eq_zero_of_right _ (v.zero_of_le_dist
      (hs y hy hz.le (hm y h).le)))
  have hc : IsLocalMax (u : J → ℝ) y := .of_forall fun z => u.le_one.trans_eq he.symm
  have hf : FlatAt w y := flat_chart hv _ _
  unfold FlatAt at *
  rw [fderiv_fun_mul (hu.differentiable one_ne_zero _) (hw.differentiable one_ne_zero _)]
  simp [hc.fderiv_eq_zero,hf]

end Flows.Billiards3D.Front.Smoothing
