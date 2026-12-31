import Flows.Billiards3D.Landing.HeirPartitionSelect

/-! # Local signed replacement estimates -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ R B N : ℝ} {f g : E3 × E3 → ℝ} {z x : E2}
  {s : Finset E2} {m : E2 → E2 → ℝ}

/-- Disk coefficients.
The coefficient includes the square of the mesh. -/
def coeff (F : Plane) (ℓ : StdPair) (f : E3 × E3 → ℝ) (δ : ℝ) (z : E2) :=
  (δ/2)^2 * value F ℓ f z

/-- Data for replacing a weighted density.
The Jacobian estimate is only needed on selected disks. -/
structure Prepared (P : Params) (ℓ : StdPair) (F : Plane) (h δ R B N : ℝ)
    (f : E3 × E3 → ℝ) (s : Finset E2) (m : E2 → E2 → ℝ) : Prop where
  plane : Centered P ℓ F h
  std : P.IsStdPair ℓ
  weight : HolderControl (fun y : ℓ.leaf => f y) P.γ N
  width : 0 < δ
  small : δ ≤ 1
  scale : 1 ≤ R
  bound : 0 ≤ B
  cover : Cover F ℓ δ R s m
  unit : ∀ z ∈ s, UnitWeight (m z)
  disk : ∀ z ∈ s, Function.support (m z) ⊆ ball z δ
  jacobian : ∀ z ∈ s, ∀ u ∈ ball z δ, ∀ v ∈ ball z δ,
    |area F ℓ u-area F ℓ v| ≤ B*‖u-v‖

namespace Prepared
variable (a : Prepared P ℓ F h δ R B N f s m)
include a

/-- The original disk lies in the domain. -/
theorem sub (hz : z ∈ s) : ball z δ ⊆ domain F ℓ :=
  (ball_subset_ball (le_mul_of_one_le_left a.width.le a.scale)).trans (a.cover.chosen z hz)

/-- Single disk approximation in chart coordinates. -/
theorem local_error (hz : z ∈ s) (hx : x ∈ ℓ.D) :
    |coeff F ℓ f δ z * pull F ℓ (m z) x - f (ℓ.phase x)*((δ/2)^2*m z (project F ℓ x))| ≤
      cost P B N * δ^P.γ * ((δ/2)^2*m z (project F ℓ x)) := by
  by_cases hm : m z (project F ℓ x) = 0
  · simp [pull,hm]
  have h₁ := freeze a.plane a.std a.weight a.width a.small (a.sub hz) hx
    (a.disk z hz hm) a.bound (a.jacobian z hz)
  have h₂ := mul_nonneg (sq_nonneg (δ/2)) ((a.unit z hz).nonneg (project F ℓ x))
  rw [coeff,pull,show (δ/2)^2*value F ℓ f z *
       (m z (project F ℓ x) / density F ℓ (project F ℓ x)) =
       value F ℓ f z / density F ℓ (project F ℓ x) * ((δ/2)^2*m z (project F ℓ x)) by ring,
    ← sub_mul,abs_mul,abs_of_nonneg h₂]
  exact mul_le_mul_of_nonneg_right h₁ h₂

/-- Positivity of the replacement constant. -/
theorem cost_nonneg : 0 ≤ cost P B N := by
  have hb := a.bound
  have hn := a.weight.nonneg
  have hc := P.c_pos
  have ht := P.b_pos
  unfold cost variation
  positivity

/-- Sum of the absolute local errors. -/
theorem sum_error (hx : x ∈ ℓ.D) :
    (∑ z ∈ s, |coeff F ℓ f δ z * pull F ℓ (m z) x -
      f (ℓ.phase x)*((δ/2)^2*m z (project F ℓ x))|) ≤ cost P B N * δ^P.γ := by
  refine (Finset.sum_le_sum (fun z hz => a.local_error hz hx)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg a.cost_nonneg
    (Real.rpow_nonneg a.width.le _)) (a.cover.le _ hx)

end Prepared

end Flows.Billiards3D.Front.Rotation.Partition
