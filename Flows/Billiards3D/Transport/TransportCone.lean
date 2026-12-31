import Flows.Billiards3D.Transport.TransportRank
import Flows.Billiards3D.Transport.TransportPlane

/-! # Closed conditions on the frame at a section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

local notation "Frame" => E2 →L[ℝ] E3
local notation "Back" => E3 →L[ℝ] E2
local notation "Jet" => E3 × Frame × Back × End3
variable {A : Frame} {R : Back} {p : E3} {K : End3} {Q : Params}

/-- Transverse cone with the spatial frame.
The recovery equation and lower bound use the orthogonal projection,
so their domains of quantification are independent of the velocity. -/
def coneSet (Q : Params) : Set Jet :=
  {x | ‖x.2.2.2‖ ≤ Q.Z ∧
    (∀ v w, ⟪x.2.2.2 v,w⟫ = ⟪v,x.2.2.2 w⟫) ∧
    x.2.2.2 x.1 = 0 ∧
    (∀ v, Q.a * ‖perpOp x.1 v‖^2 ≤ ⟪v,x.2.2.2 v⟫) ∧
    (∀ v, x.2.1 (x.2.2.1 v) = perpOp x.1 v)}

/-- Closedness across cuts. -/
theorem closed_cone (Q : Params) : IsClosed (coneSet Q) := by
  unfold coneSet
  simp only [ofPred_and,ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_iInter fun v => isClosed_le ?_ (by fun_prop)).inter
    (isClosed_iInter fun v => isClosed_eq (by fun_prop) ?_))))
  all_goals simp only [perpOp_apply]; fun_prop

/-- Testing on the orthogonal plane suffices. -/
theorem cone_mem (hp : ‖p‖ = 1) (hK : ‖K‖ ≤ Q.Z)
    (hs : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K p = 0)
    (hl : ∀ v : E3, ⟪v,p⟫ = 0 → Q.a*‖v‖^2 ≤ ⟪v,K v⟫)
    (hr : R p = 0) (he : ∀ v : E3, ⟪v,p⟫ = 0 → A (R v) = v) :
    (p,A,R,K) ∈ coneSet Q := by
  have hv (v) : ⟪perpOp p v,p⟫ = 0 := by
    simp [inner_sub_left,real_inner_smul_left,hp,real_inner_comm p v]
  refine ⟨hK,hs,hz,fun v => ?_,fun v => ?_⟩
  · apply (hl _ (hv v)).trans_eq
    rw [perpOp_apply,map_sub,map_smul,hz,smul_zero,sub_zero,inner_sub_left,
      real_inner_smul_left,← hs p v,hz,inner_zero_left,mul_zero,sub_zero]
  · simpa only [perpOp_apply,map_sub,map_smul,hr,smul_zero,sub_zero] using he _ (hv v)

/-- Consequences for the original variable directions. -/
theorem cone_data (h : (p,A,R,K) ∈ coneSet Q) :
    ‖K‖ ≤ Q.Z ∧ (∀ v, 0 ≤ ⟪v,K v⟫) ∧ (∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) ∧
    K p = 0 ∧ ∀ v : E3, ⟪v,p⟫ = 0 → Q.a*‖v‖^2 ≤ ⟪v,K v⟫ ∧ A (R v) = v := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨h₁,fun v => (mul_nonneg Q.a_pos.le (sq_nonneg _)).trans (h₄ v),h₂,h₃,fun v hv => ?_⟩
  simpa [show ⟪p,v⟫ = 0 from (real_inner_comm _ _).trans hv] using And.intro (h₄ v) (h₅ v)

end Flows.Billiards3D.Front.Rotation.Transport
