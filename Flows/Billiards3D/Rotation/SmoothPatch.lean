import Flows.Billiards3D.Rotation.SmoothCutoff

/-! # Local approximations in flight coordinates -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Extension and convolution in one chart. -/
theorem local_smooth {x : J} {r : ℝ} (hm : 0 ≤ M)
    (hi : InjOn (chart x.2) (K ∩ ball x r))
    (hl : ∀ y ∈ K ∩ ball x r, ∀ z ∈ K ∩ ball x r,
      |φ y - φ z| ≤ M * dist (chart x.2 y) (chart x.2 z))
    (hu : r ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ H : J → ℝ, ContDiff ℝ 1 H ∧ (∀ y, FlatAt H y) ∧
      ∀ y ∈ K ∩ ball x r, |φ y - H y| ≤ ε ∧ ∀ a, |angularTest H y a| ≤ M*‖a‖ := by
  let S := K ∩ ball x r
  let F := φ ∘ Function.invFunOn (chart x.2) S
  have hi' (y) (hy : y ∈ S) : F (chart x.2 y) = φ y :=
    congrArg φ (hi.leftInvOn_invFunOn hy)
  have h : LipschitzOnWith ⟨M,hm⟩ F (chart x.2 '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [Real.dist_eq,hi' y hy,hi' z hz]
    exact hl y hy z hz
  obtain ⟨g,hg,heq⟩ := h.extend_real
  obtain ⟨f,hf,hf',hs⟩ := mollify hg he
  refine ⟨f ∘ chart x.2,hf.comp (smooth_chart _),flat_chart hf _,fun y hy => ⟨?_,?_⟩⟩
  · rw [← hi' y hy,heq (mem_image_of_mem _ hy)]
    exact hs _
  apply angular_chart hf hf'
  rw [← Real.dist_eq]
  exact (show dist y.2 x.2 ≤ dist y x by rw [Prod.dist_eq];exact le_max_right _ _).trans ((mem_ball.mp hy.2).le.trans hu)

/-- A region with a single cutoff and local approximants. -/
structure Patch (K : Set J) (φ : J → ℝ) (M : ℝ) (U : Set J) where
  b : J → ℝ
  smooth : ContDiff ℝ 1 b
  compact : HasCompactSupport b
  range : ∀ y, b y ∈ Icc (0:ℝ) 1
  one : ∀ y ∈ U, b y = 1
  flat : ∀ y ∈ K, FlatAt b y
  approx : ∀ ε : ℝ, 0 < ε → ∃ H : J → ℝ, ContDiff ℝ 1 H ∧ (∀ y, FlatAt H y) ∧
    ∀ y ∈ K, b y ≠ 0 → |φ y - H y| ≤ ε ∧ ∀ a, |angularTest H y a| ≤ M*‖a‖

/-- Local cover by patches. -/
theorem patch_cover (hk : IsCompact K) (hm : 0 ≤ M) (hl : LocalBound K φ M)
    (hi : ∀ x ∈ K, ∃ r > 0, InjOn (chart x.2) (K ∩ ball x r)) (x : J) (hx : x ∈ K) :
    ∃ U : Set J, IsOpen U ∧ x ∈ U ∧ Nonempty (Patch K φ M U) := by
  obtain ⟨r,hr,h₁⟩ := hi x hx
  obtain ⟨s,hs,h₂⟩ := hl x hx
  let t := min r (min s 1)
  have ht : 0 < t := by unfold t; positivity
  have ha : InjOn (chart x.2) (K ∩ ball x t) :=
    h₁.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)))
  have hb : K ∩ ball x t ⊆ K ∩ ball x s :=
    inter_subset_inter_right _ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄,hb₅,hb₆⟩ := cutoff hk hx ht ha
  obtain ⟨U,hu,ho,hx'⟩ := _root_.mem_nhds_iff.mp hb₄
  refine ⟨U,ho,hx',⟨⟨b,hb₁,hb₂,hb₃,fun _ hy => hu hy,hb₆,?_⟩⟩⟩
  intro ε he
  obtain ⟨H,hH,hf,hg⟩ := local_smooth hm ha (fun y hy z hz => h₂ y (hb hy) z (hb hz))
    ((min_le_right _ _).trans (min_le_right _ _)) he
  exact ⟨H,hH,hf,fun y hy hn => hg y ⟨hy,hb₅ y hn⟩⟩

end Flows.Billiards3D.Front.Smoothing
