import Flows.Billiards3D.Fronts.FrontHolderWeight

/-! # Pulling the original weight back along a timed descendant -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front
open Motion

variable {T : Table} {P : Params} {ℓ m : StdPair} {n : ℕ} {s K A : ℝ}
    {f : E3 × E3 → ℝ}

/-- Uniform bound for a transported weight.
Pass from position distance to phase distance on the original leaf. -/
def pullBound (P : Params) (K : ℝ) := max 1 ((max 1 P.b⁻¹ * max K 0)^P.γ)

/-- Positivity of the common bound. -/
theorem pullBound_pos (P : Params) (K : ℝ) : 0 < pullBound P K :=
  zero_lt_one.trans_le (le_max_left _ _)

namespace Move

variable (hm : Move T P ℓ m n s K) (ha : T.Adm P) (hs : Starts T P ℓ)

include hm ha hs

/-- Recovery of the initial chart.
The negative-time action in the representation by timed descendants
is exactly the inverse chart at each point of the descendant. -/
theorem pull_chart :
    ∃ Y : E2 → E2, ∀ v ∈ m.D, Y v ∈ ℓ.D ∧ act T (-s) (m.phase v) = ℓ.phase (Y v) ∧
      ∀ u ∈ m.D, ‖ℓ.pos (Y v)-ℓ.pos (Y u)‖ ≤ K*‖m.pos v-m.pos u‖ := by
  obtain ⟨Y,hY⟩ := hm.inverse
  refine ⟨Y,fun v hv => ?_⟩
  obtain ⟨hx,he,_,hl⟩ := hY v hv
  refine ⟨hx,?_,hl⟩
  rw [he,← positive T hm.descent.time_nonneg,Motion.add ha.const.finiteHorizon
    (hs.pre.mem_Omega ha hx),neg_add_cancel,positive T le_rfl,Table.flow_zero]

/-- Image of the whole descendant. -/
theorem pull_mem {x : E3 × E3} (hx : x ∈ m.leaf) : act T (-s) x ∈ ℓ.leaf := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨Y,hY⟩ := hm.pull_chart ha hs
  exact ⟨Y v,(hY v hv).1,(hY v hv).2.1.symm⟩

/-- Two-point inverse estimate.
The cone controls the velocity on the initial leaf. -/
theorem pull_dist (hk : K ≤ A) {x y : E3 × E3} (hx : x ∈ m.leaf) (hy : y ∈ m.leaf) :
    dist (act T (-s) x) (act T (-s) y) ≤ max 1 P.b⁻¹ * max A 0 * dist x y := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨Y,hY⟩ := hm.pull_chart ha hs
  obtain ⟨hv',ev,hl⟩ := hY v hv
  obtain ⟨hu',eu,_⟩ := hY u hu
  have hp : ‖ℓ.pos (Y v)-ℓ.pos (Y u)‖ ≤ max A 0 * dist (m.phase v) (m.phase u) := by
    refine (hl u hu).trans (mul_le_mul (hk.trans (le_max_left _ _)) ?_
      (norm_nonneg _) (le_max_right _ _))
    rw [Prod.dist_eq,dist_eq_norm]
    exact le_max_left _ _
  have hd := Table.norm_vel_sub_le_inv P.a_pos.le hs.pre.std.isGen.graph hv' hu'
  rw [ev,eu,Prod.dist_eq,dist_eq_norm,dist_eq_norm,mul_assoc,max_le_iff]
  refine ⟨hp.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _)),?_⟩
  exact hd.trans (mul_le_mul (le_max_right _ _) hp (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _)))

/-- Uniform Hölder control.
A common upper bound for the inverse contraction suffices for all descendants. -/
theorem pull_holder_le (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ 1) (hk : K ≤ A) :
    HolderControl (fun x : m.leaf => f (act T (-s) x)) P.γ (pullBound P A) := by
  let Y : m.leaf → ℓ.leaf := fun x => ⟨act T (-s) x,hm.pull_mem ha hs x.property⟩
  refine ⟨(pullBound_pos _ _).le,fun x => (hf.bound (Y x)).trans (le_max_left _ _),?_⟩
  intro x y
  have hp : dist (Y x) (Y y) ≤ max 1 P.b⁻¹ * max A 0 * dist x y :=
    hm.pull_dist ha hs hk x.property y.property
  have h := hf.variation (Y x) (Y y)
  rw [one_mul] at h
  refine h.trans ((rpow_le_rpow dist_nonneg hp P.γ_pos.le).trans ?_)
  rw [Real.mul_rpow (by positivity) dist_nonneg]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Hölder control for a single descendant. -/
theorem pull_holder (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ 1) :
    HolderControl (fun x : m.leaf => f (act T (-s) x)) P.γ (pullBound P K) :=
  hm.pull_holder_le ha hs hf le_rfl

/-- Time at a descendant.
Projection commutes with the signed action on the physical phase space. -/
theorem pull_observe (hT : T.FiniteHorizon) (t : ℝ) {x : E3 × E3} (hx : x ∈ m.leaf) :
    observeAt hT t (act T (-s) x) = observeAt hT (t-s) x := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨Y,hY⟩ := hm.inverse
  have ho : m.phase v ∈ T.Omega := by
    rw [(hY v hv).2.1]
    exact Table.flow_mem_Omega (hs.pre.mem_Omega ha (hY v hv).1) hm.descent.time_nonneg
  rw [observeAt,observeAt,← flow_lift hT _ ho,← (flow hT).add,sub_eq_add_neg]

end Move
end Flows.Billiards3D.Front
