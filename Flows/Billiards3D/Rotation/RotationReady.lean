import Flows.Billiards3D.Rotation.RotationScale

/-! # Uniform initial-pair estimates on exact plane disks -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {U L : ℝ}

/-- Realization on a plane disk.
All chart identities hold everywhere on the open disk. The
measure in the last identity is normalized plane area. -/
def Realized (T : Table) (P : Params) (q p : E2 → E3) (z : E2) (d r K B : ℝ) : Prop :=
  ∃ O : E3 ≃ₗᵢ[ℝ] E3, O e3 = p z ∧
    let m := patch O q z d r
    P.IsInitialPairOf T m ∧ T.IsReady P.toTableConst m.toStdGraph ∧
      Lip K m ∧ m.bdry ≤ B/r ∧
      (∀ u ∈ ball z r, coord O q z u ∈ m.D ∧ m.phase (coord O q z u) = (q u,p u)) ∧
      ∀ f : E2 → ℝ, (∫ y in m.D, m.ρ y * f (backCoord O q z d y)) =
        (∫ u in ball z r, f u) / volume.real (ball z r)

/-- Uniform choice of the plane disk.
The fixed enlargement factor supplies the neighborhood required
for the graph and its curvature estimates. -/
theorem realize (T : Table) (P : Params) (hU : 0 ≤ U) (hl : 0 ≤ L) :
    ∃ R ε K B : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ K ∧ 0 < B ∧
    ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (r : ℝ),
      r ∈ Ioo (0:ℝ) ε → ‖a‖ ≤ 1/4 →
      let d := R*r
      Regular (ball z d) τ g L →
      (∀ u ∈ ball z d, |time τ z a u| ≤ U) →
      Surface P (front F τ g z a) (velocity F g a) z d (expansion P U) →
      (∀ u ∈ ball z d, Clear T P (front F τ g z a u,velocity F g a u)) →
      Realized T P (front F τ g z a) (velocity F g a) z d r K B := by
  obtain ⟨C,hC,hq⟩ := derivative_bounds hU hl
  obtain ⟨K,hK,hk⟩ := uniform_lip P hU hl
  let E := expansion P U
  have hE : 0 < E := by have := P.b_pos; unfold E expansion; positivity
  let M := (E/2)⁻¹
  have hM : 0 < M := by unfold M; positivity
  let A := C⁻¹^2
  let B := 2*M^2
  let H := 4*M*(M*(C*M*M))
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  obtain ⟨ε,he,hε⟩ := thresholds P ha H C K
  let R := 1+4*C/E
  have hR : 1 < R := lt_add_of_pos_right _ (by positivity)
  let N := B*C*boundaryFactor
  refine ⟨R,ε,K,max 1 N,hR,he,hK,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro F τ g z a r hr ha' d hreg ht hs hf
  obtain ⟨O,ho⟩ := exists_rot (hs.norm z (mem_ball_self hs.radius))
  obtain ⟨h₁,h₂⟩ := hq F τ g z a d hreg ha' ht
  have h₃ : r < d := lt_mul_of_one_lt_left hr.1 hR
  have h₄ : C*r ≤ E*d/4 := by
    have h₅ : 4*C/E ≤ R := by unfold R; linarith
    have h₆ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hE).mp h₅) hr.1.le
    unfold d
    linarith only [h₆]
  obtain ⟨hδ,hH,hZ⟩ := hε r hr
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hs.plane_pair ho hC h₁ hr.1 h₃ h₄ hδ ha hb hh
    (hs.jacobian ho hC h₁ h₂) hH hK (hk F τ g z a d _ O hreg ha' ht hs ho h₄) hZ hf
  exact ⟨O,ho,h₅,h₆,h₇,h₈.trans (div_le_div_of_nonneg_right (le_max_right _ _) hr.1.le),h₉,h₁₀⟩

end Flows.Billiards3D.Front.Rotation
