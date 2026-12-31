import Flows.Billiards3D.Transport.TransportTurn
import Flows.Billiards3D.Transport.EndLocalAngularWeight

/-! # The angular density on all retained histories -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

/-- Contraction at every retained step. -/
theorem Ready.angle (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ D.live k) :
    ⟪D.angle k p,(D.pos k p).2⟫ = 0 ∧
    ‖D.angle k p‖ ≤ ‖D.angle 0 p‖ * Angular.factor U.Q ^ k := by
  induction k with
  | zero => exact ⟨h.perp_initial hu hl,by simp⟩
  | succ k ih =>
    have hx : p ∈ D.live k := retained_mono (Nat.le_succ k) hc
    obtain ⟨hp,hb⟩ := ih hx
    obtain ⟨hn,he⟩ := h.step hu hl (subset_closure hx)
    refine ⟨he _ hp,?_⟩
    rw [Disk.angle,pow_succ,← mul_assoc,mul_comm _ (Angular.factor U.Q)]
    exact ((D.N k p).le_opNorm _).trans (mul_le_mul hn hb (norm_nonneg _)
      (factor_mem U.Q).1.le)

/-- Geometric hypotheses of the signed recurrence. -/
theorem Ready.regularAt (h : D.Ready U) (k : ℕ) (p : Label)
    (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1) (hc : ∀ i < k, D.cut i p ≠ 0) :
    D.RegularAt k p := by
  have hx : p ∈ D.live k := ⟨hu,h.inside hl,hc⟩
  obtain ⟨_,hne,hs,hz,hk⟩ := cone_data (h.cone hu hl (subset_closure hx))
  exact ⟨(h.smooth hu hl (subset_closure hx)).slice,(h.omega hu hl k).1.2.1,
    (h.angle hu hl hx).1,hs,hz,hne,fun w hw => ⟨(hk w hw).2,rfl⟩⟩

/-- Uniform size before multiplying by the plane density. -/
theorem angle_size (U : Bounds) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Disk}, D.Ready U → ∀ k (p : Label), p.2 ∈ Ioo (0:ℝ) 1 → p ∈ D.live k →
      ‖D.angle k p‖ ≤ A * D.e * Angular.factor U.Q ^ k := by
  obtain ⟨A,hA,hg⟩ := variation U.L U.nonneg.2.2.2
  refine ⟨A,hA.le,?_⟩
  intro D h k p hl hx
  have hu := hx.1
  have he := hg D.F D.g D.a p.1 p.2 ((h.regular.smooth _ hu).1.differentiableAt one_ne_zero)
    (h.regular.bound _ hu) (Rotation.inside (h.regular.small _ hu)
      ((h.inside hl).le.trans (h.aperture.2.trans h.radius.2)))
  have hm : ‖D.angle 0 p‖ ≤ A*D.e :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans he.2.2).trans
      (mul_le_mul_of_nonneg_left h.tilt hA.le)
  exact (h.angle hu hl hx).2.trans
    (mul_le_mul_of_nonneg_right hm (pow_nonneg (factor_mem U.Q).1.le k))

/-- Uniform angular density including the endpoint convention. -/
theorem angular_weight (U : Bounds) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Disk} {ψ : E2 → ℝ} {κ : ℝ → ℝ}, D.Ready U →
      Kernels D.z D.δ D.e C D.m ψ κ → ∀ k p,
      ‖D.v k p‖ ≤ A * D.e * Angular.factor U.Q ^ k := by
  obtain ⟨A,hA,ha⟩ := angle_size U
  refine ⟨2*C*A,by positivity,?_⟩
  intro D ψ κ h hk k p
  have he := h.aperture.1
  have hf := (factor_mem U.Q).1
  by_cases hw : D.weight k p = 0
  · simp [Disk.v,hw]; positivity
  unfold Disk.v
  split
  next hl =>
    have h₀ : D.m p.1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have hx : p ∈ D.live k := ⟨hk.disk _ h₀,h.inside hl,weight_prefix hw⟩
    have hp (i) : D.cut i p ∈ Icc (0:ℝ) 1 := globalCut_range _ _ _ _
    have hm : |D.weight k p| ≤ 2*C := by
      rw [weight,abs_mul,Finset.abs_prod]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => abs_nonneg _) (fun i _ => by rw [abs_of_nonneg (hp i).1]; exact (hp i).2))).trans
        (scaled_kernel hk h.radius.1 hC _)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hm (ha h k p hl hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  next => rw [norm_zero]; positivity

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
