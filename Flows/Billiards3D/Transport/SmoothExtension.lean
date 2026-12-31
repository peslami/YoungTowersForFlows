import Flows.Billiards3D.Transport.SmoothExact

/-! # Extension of local first derivatives on the section -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

variable {V : J → E3 → ℝ}

/-- Globalizing one germ. -/
theorem local_match {x : J} {f : J → ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hm : ∀ᶠ y in 𝓝[K] x, Matches φ V f y) :
    ∃ r > 0, ∃ H : J → ℝ, ContDiff ℝ 1 H ∧ ∀ y ∈ K ∩ ball x r, Matches φ V H y := by
  have he := (hf.eventually (by simp)).and (eventually_nhdsWithin_iff.mp hm)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  let b : ContDiffBump x := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let H := fun y => b y * f y
  refine ⟨r/2,by positivity,H,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ ball x r
    · have hb : ContDiff ℝ 1 (b : J → ℝ) := b.contDiff
      exact hb.contDiffAt.mul (h hy).1
    have hu : b.rOut < dist y x := by
      change 3*r/4 < _
      linarith [not_lt.mp (mt mem_ball.mpr hy)]
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hu)] with z hz
    exact mul_eq_zero_of_left (b.zero_of_le_dist (le_of_lt hz)) _
  intro y hy
  have hh := (h (ball_subset_ball (show r/2 ≤ r by linarith) hy.2)).2 hy.1
  have hu : H =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_ball.mem_nhds hy.2] with z hz
    change b z * f z = f z
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
  unfold Matches FlatAt angularTest at *
  rwa [hu.eq_of_nhds,hu.fderiv_eq]

/-- Extension over finitely many balls. -/
theorem extend_balls {ι : Type*} {x : ι → J} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hh : ∀ i, ∃ H : J → ℝ, ContDiff ℝ 1 H ∧
      ∀ y ∈ K ∩ ball (x i) (r i), Matches φ V H y) (s : Finset ι) :
    ∃ G : J → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      ∀ y ∈ K, y ∈ ⋃ i ∈ s, ball (x i) (r i/2) → Matches φ V G y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,contDiff_const,HasCompactSupport.zero,by simp⟩
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨H,hH,hf⟩ := hh i
    obtain ⟨G,hG,hk,hg⟩ := ih
    let b : ContDiffBump (x i) := ⟨r i/2,r i,half_pos (hr i),half_lt_self (hr i)⟩
    have hb : ContDiff ℝ 1 (b : J → ℝ) := b.contDiff
    refine ⟨blend b H G,(hb.mul hH).add ((contDiff_const.sub hb).mul hG),
      b.hasCompactSupport.mul_right.add hk.mul_left,fun y hy hu =>
      blend_matches hb hH hG (fun _ => ⟨b.nonneg,b.le_one⟩) ?_ ?_⟩
    · exact fun hn => hf y ⟨hy,mem_ball.mpr (lt_of_not_ge fun h => hn (b.zero_of_le_dist h))⟩
    exact fun hn => hg y hy (hu.resolve_left fun h => hn
      (b.one_of_mem_closedBall (ball_subset_closedBall h)))

/-- Extension of the test on a compact section. -/
theorem extend_test (hk : IsCompact K)
    (hl : ∀ x ∈ K, ∃ f : J → ℝ, ContDiffAt ℝ 1 f x ∧ ∀ᶠ y in 𝓝[K] x, Matches φ V f y) :
    ∃ G : J → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ y ∈ K, Matches φ V G y := by
  have h (x : K) := (hl x x.property).elim fun _ hf => local_match hf.1 hf.2
  choose r hr hh using h
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun x : K => ball (x:J) (r x/2))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,mem_ball_self (half_pos (hr _))⟩)
  obtain ⟨G,hG,hc,hg⟩ := extend_balls (x := fun x : K => (x:J)) hr hh s
  exact ⟨G,hG,hc,fun y hy => hg y hy (hs hy)⟩

end Flows.Billiards3D.Front.Smoothing
