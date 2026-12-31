import Flows.Billiards3D.Rotation.RotationOrbitDescendantCover
import Flows.Billiards3D.Transport.PartsPlaneArea
import Flows.Billiards3D.Transport.WeakChart
import Flows.Billiards3D.Transport.EndLocalOrbitPlane

/-! # From a timed descendant to the original disk coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open Angular.Jacobian
variable {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {q p : E2 → E3} {z a u : E2}
    {m : StdPair} {d δ L M H B C : ℝ} {ψ : E2 → E2} {c : E2 → ℝ}
    {O : E3 ≃ₗᵢ[ℝ] E3}

/-- The inverse chart lands on the specified disk. -/
theorem on_disk (h : Surface P q p z d L) (ho : O e3 = p z) (hd : δ < d)
    (hx : u ∈ (patch O q z d δ).D) :
    backCoord O q z d u ∈ ball z δ ∧
    (patch O q z d δ).phase u = (q (backCoord O q z d u),p (backCoord O q z d u)) := by
  have hx' : u ∈ coord O q z '' ball z d := image_mono (ball_subset_ball hd.le) hx
  refine ⟨?_,h.chart_phase (r := δ) ho hx'⟩
  obtain ⟨v,hv,rfl⟩ := hx
  rwa [(h.inverse ho).1 (back_mem hx').1 (ball_subset_ball hd.le hv) (back_mem hx').2]

/-- The full inverse chart has nonvanishing determinant. -/
theorem plane_change (h : Surface P q p z d L) (ho : O e3 = p z) (hd : δ < d)
    (hm : T.IsPair P m) (hψ : Distorted T P (patch O q z d δ) m t C ψ c)
    (hw : ∀ x ∈ coord O q z '' ball z d, 0 < jac (backCoord O q z d) x) :
    Change m.D (backCoord O q z d ∘ ψ) := by
  have hmem (v) (hv : v ∈ m.D) : ψ v ∈ coord O q z '' ball z d :=
    image_mono (ball_subset_ball hd.le) (hψ.mem v hv)
  refine ⟨hm.std.isGen.graph.isOpen,fun v hv =>
    ((h.inverse ho).2.2 _ (hmem v hv)).comp v (hψ.smooth v hv),?_,?_⟩
  · intro x hx y hy e
    have he : ψ x = ψ y := (back_mem (hmem x hx)).2.symm.trans
      ((congrArg (coord O q z) e).trans (back_mem (hmem y hy)).2)
    apply m.phase_injective
    rw [hψ.phase x hx,hψ.phase y hy,he]
  intro v hv
  rw [det_comp (((h.inverse ho).2.2 _ (hmem v hv)).differentiableAt one_ne_zero)
    ((hψ.smooth _ hv).differentiableAt one_ne_zero)]
  exact mul_ne_zero (abs_pos.mp (hw _ (hmem v hv))) (hψ.det _ hv)

/-- Contraction in the original disk coordinates. -/
theorem disk_contraction {k : ℕ} (ha : T.Adm P)
    (h : Surface P q p z d L) (ho : O e3 = p z) (hd : δ < d)
    (h₀ : T.IsPre P (patch O q z d δ)) (hm : T.IsPair P m)
    (hψ : Distorted T P (patch O q z d δ) m t C ψ c)
    (hM : Move T P (patch O q z d δ) m k t M) (hM' : 0 ≤ M)
    {u v} (hu : u ∈ m.D) (hv : v ∈ m.D) :
    ‖backCoord O q z d (ψ u)-backCoord O q z d (ψ v)‖ ≤ 2*M/L*‖u-v‖ := by
  obtain ⟨hx,he⟩ := on_disk h ho hd (hψ.mem _ hu)
  obtain ⟨hy,hf⟩ := on_disk h ho hd (hψ.mem _ hv)
  have h₁ := h.expand _ (ball_subset_ball hd.le hy) _ (ball_subset_ball hd.le hx)
  have h₂ := (descendant_chart ha h₀ hM hψ hu).2 v hv
  rw [show q _ = _ from (congrArg Prod.fst he).symm,
    show q _ = _ from (congrArg Prod.fst hf).symm] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ h.lower,mul_comm _ L]
  exact (h₁.trans h₂).trans ((mul_le_mul_of_nonneg_left
    ((hm.std.isGen.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hv hu) hM').trans_eq (by ring))

end Flows.Billiards3D.Front.Rotation.Transport
