import Flows.Billiards3D.Towers.JoinCocycle
import Flows.Billiards3D.Towers.JoinMetricBounds

/-! # Common origins and their spatial bounds -/

open Set Real Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    {z : Orbit T} {β C lam γ K L δ U : ℝ} {n₀ N : ℕ}

namespace Block

/-- Point domain. -/
theorem point_domain (A : Block (periodic hT)) (p : A.I × A.J) :
    A.point p ∈ domain T := by
  rw [← A.orbit_point p]
  exact project_mem hT (Table.sigma_subset_Omega (offset_pos hT).le ((A.orbitAt p).on_section 0))

/-- Stable and unstable origins with fixed references. -/
def stable (A : Block (periodic hT)) (v : A.J) (x : A.I) (y : A.J) :=
  (flow hT).act (A.a x v y) (A.point (x,y))

/-- Unstable. -/
def unstable (A : Block (periodic hT)) (u : A.I) (U : ℝ) (x : A.I) (y : A.J) :=
  (flow hT).act (A.b y u x - U) (A.point (x,y))

end Block

namespace Coded
variable (p : Coded (periodic hT) z β n₀ N C lam)

/-- Choice of the common translation.
The bound uses only the zero index in Q2 and Q6. -/
theorem b_uniform {H : p.block.I × p.block.J → ℝ} (h₂ : p.block.Q2 δ L) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) (y : p.block.J) (u x : p.block.I) :
    |p.block.b y u x| ≤ L*K := by
  have he : ((u,y),(x,y)) ∈ p.forwardPairs 0 := by rw [p.forwardPairs_zero]; trivial
  have h := (h₆ u x 0 ⟨y,he⟩ y y).1
  rw [Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
  exact (Block.b_bound h₂ y u x).trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans hL))

/-- Lipschitz bounds for the two offsets and their difference. -/
theorem origins_lip (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₂ : p.block.Q2 δ L) (hL : 1 ≤ L) (h₆ : p.block.Q6 H γ K) (hp : ∀ r, 0 < H r)
    (u : p.block.I) (v : p.block.J) (U : ℝ) :
    letI := p.futureMetric hγ
    let a := fun x y => p.block.a x v y
    let b := fun x y => p.block.b y u x - U
    ∀ x x' y, |a x y - a x' y| ≤ K*dist x x' ∧
      |b x y - b x' y| ≤ L*K*dist x x' ∧
      |(a x y-b x y)-(a x' y-b x' y)| ≤ (K+L*K)*dist x x' := by
  let := p.futureMetric hγ
  intro a b x x' y
  have hs : |a x y - a x' y| ≤ K*dist x x' := (p.metric_q6 hγ h₆ hp x x' v y).2.1
  have hu : |b x y - b x' y| ≤ L*K*dist x x' := by
    rw [abs_sub_comm]
    unfold b
    rw [Block.b_sub h₂, mul_assoc]
    exact (Block.b_bound h₂ y x x').trans (mul_le_mul_of_nonneg_left
      (p.metric_q6 hγ h₆ hp x x' y y).1 (zero_le_one.trans hL))
  refine ⟨hs,hu,?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add hs hu)

/-- For Lemma 21.2. Past observations in the common origins. -/
theorem unstable_integral_shift (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (D : Control T) (h₂ : p.block.Q2 δ L) (hδ : 0 < δ) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) (hU : ∀ y u x, offset T + p.block.b y u x ≤ U)
    (u x x' : p.block.I) (y : p.block.J) (t : ℝ) (ht : 1 ≤ t)
    (g : Phase T → ℝ) (hg : Framework.HolderControl g 1 1) :
    letI := p.futureMetric hγ
    (∫ s in (0:ℝ)..1, |g ((flow hT).act (s-t) (p.block.unstable u U x y)) -
      g ((flow hT).act (s-t) (p.block.unstable u U x' y))|^2) ≤
      (2*(1+D.L+offset T) + 8*(1-exp (-δ))⁻¹)*L*K*dist x x' := by
  let := p.futureMetric hγ
  unfold Block.unstable
  simp_rw [← (flow hT).add,flow_eq hT _ (p.block.point_domain _)]
  exact p.aligned hγ D h₂ hδ hL h₆ x x' y (by linarith only [hU y u x])
    (Block.b_sub h₂ y u x x' U) ht g hg

/-- For Lemma 21.2. Unstable integral. -/
theorem unstable_integral (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (D : Control T) (h₂ : p.block.Q2 δ L) (hδ : 0 < δ) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) (hU : offset T + L*K ≤ U)
    (u x x' : p.block.I) (y : p.block.J) (t : ℝ) (ht : 1 ≤ t)
    (g : Phase T → ℝ) (hg : Framework.HolderControl g 1 1) :
    letI := p.futureMetric hγ
    (∫ s in (0:ℝ)..1, |g ((flow hT).act (s-t) (p.block.unstable u U x y)) -
      g ((flow hT).act (s-t) (p.block.unstable u U x' y))|^2) ≤
      (2*(1+D.L+offset T) + 8*(1-exp (-δ))⁻¹)*L*K*dist x x' :=
  p.unstable_integral_shift hγ D h₂ hδ hL h₆
    (fun y u x => (add_le_add_right (abs_le.mp (p.b_uniform h₂ hL h₆ y u x)).2 _).trans hU)
    u x x' y t ht g hg

end Coded
end Flows.Billiards3D.Section
