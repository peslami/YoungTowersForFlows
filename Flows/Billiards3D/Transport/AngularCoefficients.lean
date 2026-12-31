import Flows.Billiards3D.Transport.AngularExtension

/-! # Uniform bounds for the angular coefficients -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular

namespace Reflection

variable {P : Params} {p n : E3} {K : Mat} {τ s κ : ℝ}

/-- Before. -/
def before (x : State) : End3 := 1 - x.1.2.2.1 • pre x
/-- After. -/
def after (κ : ℝ) (x : State) : End3 := 1 - x.1.2.2.2 • result κ x
/-- Normal. -/
def normal (κ : ℝ) (x : State) :=
  after κ x * reflect x.1.1 * before x
/-- Coefficient. -/
def coefficient (κ : ℝ) (x : State) :=
  before x * (x.1.2.2.1 • (1 : End3) + x.1.2.2.2 • (reflect x.1.1 * normal κ x))

/-- Matrix agreement. -/
theorem matrix_agreement (hk : 0 < κ) (hi : ⟪p,n⟫ < 0)
    (hx : ((n,p,τ,s),liftMat K) ∈ domain P) :
    let x := ((n,p,τ,s),liftMat K)
    normal κ x = liftMat (normalMap κ n p τ s K) ∧
    ∀ w, coefficient κ x w = tangent κ n p τ s K w := by
  intro x
  have hn : ‖n‖ = 1 := by simpa using hx.1.1.1.1
  have hp : ‖p‖ = 1 := by simpa using hx.1.1.1.2.1
  have := P.τmin_pos
  have ht : 0 ≤ τ := le_trans (by positivity : 0 ≤ P.τmin/4) hx.1.1.1.2.2.1.1
  have hs : 0 ≤ s := le_trans (by positivity : 0 ≤ P.τmin/4) hx.1.1.1.2.2.2.1
  have hK : ∀ v, 0 ≤ ⟪v,K v⟫ := hx.2
  have h1 := isUnit_one_add_smul ht hK
  have h2 : IsUnit (1+s • outgoing κ n p τ K) := by
    rw [outgoing,thetaOp_eq_Kop hn hp hi.ne]
    exact isUnit_one_add_smul hs (Kop_nonneg hn hi hk.le (Uop_nonneg ht h1 hK))
  have he : pre x = liftMat (Uop τ K) := (lift_free τ K).symm
  have hv : result κ x = liftMat (Uop s (outgoing κ n p τ K)) :=
    (agrees_near hk hi hx).eq_of_nhds.trans (update_eq _ _ _ _ _ K)
  have hu : before x = liftMat (res τ K) := by
    rw [before,he]
    exact ContinuousLinearMap.ext (sub_smul_Uop h1)
  have ha : after κ x = liftMat (res s (outgoing κ n p τ K)) := by
    rw [after,hv]
    exact ContinuousLinearMap.ext (sub_smul_Uop h2)
  have eq : normal κ x = liftMat (normalMap κ n p τ s K) := by
    rw [normal,ha,hu,reflect_eq,normalMap,map_mul,map_mul]
    rfl
  refine ⟨eq,fun w => ?_⟩
  rw [coefficient,hu,eq,reflect_eq]
  rfl

/-- Smooth normal. -/
theorem smooth_normal (hk : 0 < κ) {x : State} (hx : x ∈ domain P) :
    ContDiffAt ℝ ∞ (normal κ) x := by
  have ht : ContDiffAt ℝ ∞ (fun y : State => y.1.2.2.1) x := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun y : State => y.1.2.2.2) x := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun y : State => reflect y.1.1) x :=
    (ref_smooth _).comp x (f := fun y : State => y.1.1) (by fun_prop)
  have hu : ContDiffAt ℝ ∞ before x := contDiffAt_const.sub (ht.smul (pre_smooth hx))
  have hv : ContDiffAt ℝ ∞ (after κ) x :=
    contDiffAt_const.sub (hs.smul (smooth hk hx).2.2)
  have hn : ContDiffAt ℝ ∞ (normal κ) x := (hv.mul hr).mul hu
  exact hn

/-- Smooth coefficient. -/
theorem smooth_coefficient (hk : 0 < κ) {x : State} (hx : x ∈ domain P) :
    ContDiffAt ℝ ∞ (coefficient κ) x := by
  have ht : ContDiffAt ℝ ∞ (fun y : State => y.1.2.2.1) x := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun y : State => y.1.2.2.2) x := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun y : State => reflect y.1.1) x :=
    (ref_smooth _).comp x (f := fun y : State => y.1.1) (by fun_prop)
  have hu : ContDiffAt ℝ ∞ before x := contDiffAt_const.sub (ht.smul (pre_smooth hx))
  have hv : ContDiffAt ℝ ∞ (after κ) x :=
    contDiffAt_const.sub (hs.smul (smooth hk hx).2.2)
  have hn : ContDiffAt ℝ ∞ (normal κ) x := (hv.mul hr).mul hu
  exact hu.mul ((ht.smul contDiffAt_const).add (hs.smul (hr.mul hn)))

/-- Compact bound. -/
theorem compact_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set X} {f : X → Y}
    (hc : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ‖f x‖ ≤ M ∧ ‖fderiv ℝ f x‖ ≤ M := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := f)
    (fun v hv => (h v hv).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun v hv => ((h v hv).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
  exact ⟨max 0 (max C D),le_max_left _ _,fun v hv =>
    ⟨(hC v hv).trans (le_max_of_le_right (le_max_left _ _)),
      (hD v hv).trans (le_max_of_le_right (le_max_right _ _))⟩⟩

/-- Coefficient bound. -/
theorem coefficient_bound (P : Params) (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E2 → State) (u : E2) (c D : ℝ), 0 < c →
      X u ∈ domain P → DifferentiableAt ℝ X u → ‖fderiv ℝ X u‖ ≤ D/c →
      DifferentiableAt ℝ (coefficient κ ∘ X) u ∧
        ‖fderiv ℝ (coefficient κ ∘ X) u‖ ≤ C*D/c := by
  obtain ⟨C,hC,hb⟩ := compact_bound (f := coefficient κ) (compact P)
    (fun _ hx => (smooth_coefficient hk hx).of_le (by simp))
  refine ⟨C,hC,fun X u c D _ hx hd he => ?_⟩
  have h1 := (smooth_coefficient hk hx).differentiableAt (by simp)
  refine ⟨h1.comp u hd,?_⟩
  rw [fderiv_comp u h1 hd,mul_div_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb _ hx).2 he (norm_nonneg _) hC)

/-- Bounded variation. -/
theorem bounded_variation {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} {f : X → E}
    (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  have hl : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨k,t,ht,h⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨k,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨C,h⟩ := hl.exists_lipschitzOnWith_of_compact hs
  exact ⟨C,C.coe_nonneg,fun x hx y hy => by
    simpa only [dist_eq_norm] using h.dist_le_mul x hx y hy⟩

/-- Normal bound. -/
theorem normal_bound (P : Params) (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ domain P, ∀ y ∈ domain P,
      ‖normal κ x - normal κ y‖ ≤ C * ‖x-y‖ :=
  bounded_variation (compact P) (fun _ hx => (smooth_normal hk hx).of_le (by simp))

end Reflection

end Flows.Billiards3D.Front.Angular
