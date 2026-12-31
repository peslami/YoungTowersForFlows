import Flows.Billiards3D.Transport.EndLocalInjective

/-! # Secants of the cutoff factors -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Difference of two bounded products. -/
theorem mul_gap {u v p q : ℝ} (hv : |v| ≤ 1) (hp : |p| ≤ 1) :
    |u*p-v*q| ≤ |u-v|+|p-q| := by
  rw [show u*p-v*q = (u-v)*p + v*(p-q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hp
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hv

/-- Secants of a bump. -/
theorem bump {u C : ℝ} (f : ContDiffBump u) (hf : ∀ r, |deriv f r| ≤ C) (x y : ℝ) :
    |f x-f y| ≤ C*|x-y| := by
  have hh := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := (f : ℝ → ℝ)) (fun z _ => f.contDiff.contDiffAt.differentiableAt one_ne_zero)
    (fun z _ => by simpa using hf z) (mem_univ y) (mem_univ x)
  simpa using hh

/-- Cutoff factor bound.
The signed height is unchanged by translation along a free flight.
Only the longitudinal argument uses the section clock. -/
theorem factor_gap (T : Table) (P : Params) :
    ∃ C ≥ 0, ∀ {σ τ R : ℝ} {a b : J}, 0 < σ → ‖a.1.2‖ = 1 → ‖b.1.2‖ = 1 →
    ∀ i z, ‖(Smoothing.chart τ a).1-T.ctr i z‖ ≤ R →
      ‖(Smoothing.chart τ b).1-T.ctr i z‖ ≤ R →
    |Guard.factor T P σ (i,z) a.1-Guard.factor T P σ (i,z) b.1| ≤
      C*(heightCost R * dist (Smoothing.chart τ a) (Smoothing.chart τ b) / σ) +
      C*((1+R)*dist (Smoothing.chart τ a) (Smoothing.chart τ b) + |a.2-b.2|) := by
  obtain ⟨C,hC,hr,hw⟩ := Guard.bump_uniform T P
  refine ⟨C,hC,?_⟩
  intro σ τ R a b hs hp hq i z hx hy
  have hh := height (x := Smoothing.chart τ a) (y := Smoothing.chart τ b)
    hp hq hx hy (T.radius i)
  have hl := longitudinal (x := Smoothing.chart τ a) (y := Smoothing.chart τ b) hp hy
  rw [shift,shift,tanH_flow0 hp,tanH_flow0 hq,← shift,← shift] at hh
  rw [shift,shift,tanS_flow0 hp,tanS_flow0 hq,← shift,← shift] at hl
  unfold Guard.factor
  rw [abs_sub_comm,sub_sub_sub_cancel_left]
  refine (mul_gap (by rw [abs_of_nonneg Guard.radial.nonneg]; exact Guard.radial.le_one)
    (by rw [abs_of_nonneg (ContDiffBump.nonneg _)]; exact ContDiffBump.le_one _)).trans
      (add_le_add ((bump _ hr _ _).trans ?_) ((bump _ (hw i) _ _).trans ?_))
  · rw [← sub_div,abs_div,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hs.le) hC
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [neg_sub_neg,abs_sub_comm,abs_le]
  dsimp only at hl ⊢
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,
    (abs_le.mp (le_refl |a.2-b.2|)).1,(abs_le.mp (le_refl |a.2-b.2|)).2]

end Flows.Billiards3D.Front.EndLocal
