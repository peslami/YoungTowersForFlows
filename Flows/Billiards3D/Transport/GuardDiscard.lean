import Flows.Billiards3D.Transport.GuardRelative

/-! # The geometric grazing loss in the signed transport estimates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Rotation
variable {z a : E2} {r d L : ℝ} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
/-- Uniform loss at every stage of the transport.
All endpoints and intermediate tilts share one bound. The constants
are chosen before the front, tilt, scale, decay factor and index. -/
theorem discarded (hT : T.Adm P) (ha : Collision.Small T P)
    {A B K h J : ℝ} (hB : 0 ≤ B) (hg : Growth T P A B K)
    (hr : room P h) (hj : 0 ≤ J) :
    ∃ R ε C : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ ℓ, Recent T P ℓ → Lip J ℓ → ∀ F, Centered P ℓ F h →
    ∀ z a r e θ, r ∈ Ioc (0:ℝ) ε → e ∈ Ioc (0:ℝ) r → θ ∈ Ioo (0:ℝ) 1 →
      ‖a‖ ≤ e → ball z (R*r) ⊆ domain F ℓ →
      let f := χ T P F (delay F ℓ h) (grad F ℓ) z a r e θ
      ∀ n : ℕ, Measurable (f n) ∧ (∀ x, f n x ∈ Icc (0:ℝ) 1) ∧
        (diskLabels z r).real {x | f n x ≠ 1} ≤ C*Real.sqrt (e/r)*θ^n := by
  obtain ⟨L,hL,hreg⟩ := regular P h hj
  obtain ⟨R,ε,C,hR,hε,hC,H⟩ := rotated_loss hT ha hB hg hr hL
  have hp := Real.pi_pos
  refine ⟨R,ε,3*(Real.pi*C),hR,hε,by positivity,?_⟩
  intro ℓ hℓ hl F hF z a r e θ hδ he hθ hₐ hd f n
  obtain ⟨i,w,hpatch⟩ := hℓ.patches hT hr.2.1 hF (hreg ℓ F hF hl)
  have hi := hpatch z (R*r) hd
  have hm : Measurable (f n) := (globalCut_meas _ _ _).comp
    (point_meas (le_mul_of_one_le_left hδ.1.le hR.le) hi.regular n)
  refine ⟨hm,fun _ => globalCut_range _ _ _ _,?_⟩
  have hw := width_pos hδ.1 he.1 hθ.1 n
  have hw' : width r e θ n ≤ ε := by
    apply (width_le hδ.1 he.1 hθ n).1.trans
    rw [width,pow_zero,mul_one]
    apply le_trans _ hδ.2
    exact Real.sqrt_le_iff.mpr ⟨hδ.1.le,by rw [sq]; exact mul_le_mul_of_nonneg_left he.2 hδ.1.le⟩
  have h₀ := hδ.1
  have h₁ := he.1
  have h₂ := hθ.1
  have hbound (l : ℝ) (hl' : l ∈ Icc (0:ℝ) 1) :
      planeLabels z r {u | f n (u,l) ≠ 1} ≤ ENNReal.ofReal (Real.pi*(C*width r e θ n/r)) := by
    have hu : MeasurableSet {u | f n (u,l) ≠ 1} := (measurableSet_eq_fun
      (hm.comp (measurable_id.prodMk measurable_const)) measurable_const).compl
    have hv : ‖l • a‖ ≤ ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl'.2).trans (hₐ.trans (he.2.trans hδ.2))
    apply plane_loss h₀ hu
    apply H hδ hv hi n _ ⟨hw,hw'⟩ _ hu
    intro u hx hcut
    change globalCut T P _ (point T P F _ _ z a r n (u,l)) ≠ 1 at hcut
    rwa [point_eq hx hl'] at hcut
  apply (label_loss h₀ (by positivity) hm hbound).2.trans_eq
  rw [mul_assoc (3 * _) _ _,← relative_width h₀ h₁ n]
  ring

end Flows.Billiards3D.Front.Guard
