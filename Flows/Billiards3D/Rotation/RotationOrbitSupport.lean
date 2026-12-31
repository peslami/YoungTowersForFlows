import Flows.Billiards3D.Rotation.RotationOrbitCompactSlice
import Flows.Billiards3D.Transport.TransportDuration

/-! # The support of both representations of the transported functional -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {t σ e θ ε : ℝ} {n : ℕ} {x : X}

/-- A common margin on a sufficiently small incoming patch.
The constants are independent of the plane, collision history and tilt. -/
theorem uniform_orbit_margin (ha : T.Adm P) (hr : room P h) (hl : 0 ≤ L) :
    ∃ R ε : ℝ, 1 < R ∧ 0 < ε ∧
    ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z : E2) (d e : ℝ)
      (i : Fin T.k) (w : Fin 3 → ℤ), d ∈ Ioc (0:ℝ) ε → e ≤ d →
      Incoming T P h L F τ g z (R*d) i w → OrbitMargin T P F τ g z d e ε := by
  obtain ⟨R,η,_,_,hR,hη,_,_,H⟩ := rotated_with_surface ha hr hl
  have hp := P.sf_pos
  let ε := min η (min (1/4) (P.sf/2))
  refine ⟨R,ε,hR,by unfold ε; positivity,?_⟩
  intro F τ g z d e i w hd he hi u hu b hb
  have hd' := hd.2.trans (min_le_left _ _)
  have hb' := (hb.trans he).trans hd.2
  obtain ⟨hsize,_,_,hgeo⟩ := H F τ g z b d i w hd.1 hd' ((hb.trans he).trans hd') hi
  have hu' := ball_subset_ball (le_mul_of_one_le_left hd.1.le hR.le) hu
  refine ⟨inside (hi.regular.small _ hu') (hb'.trans ((min_le_right _ _).trans (min_le_left _ _))),
    hi.time_le hr hsize (hb'.trans ((min_le_right _ _).trans (min_le_right _ _))) hu',?_⟩
  intro s hs j y
  exact (add_le_add_right (min_le_left _ _) _).trans ((hgeo u hu).1 s hs j y)

/-- All intermediate rays are admissible. -/
theorem OrbitMargin.rays (hgeo : OrbitMargin T P F τ g z d e ε) (hε : 0 < ε) (ha : ‖a‖ ≤ e) :
    Transport.Rays T P F τ g z a d := by
  intro u hu l hl
  have hb : ‖l • a‖ ≤ e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans ha
  obtain ⟨hv,ht,hf⟩ := hgeo u hu _ hb
  exact ⟨(unit F hv).1,clear_of_margin hε hf,ht⟩

namespace Transport
local notation "Label" => E2 × ℝ
variable {C : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {K : Set J}
    (hk : ∀ a : E2, ‖a‖ ≤ e → ∀ p : Label,
      (0 < n → χ T P F τ g z a d e θ (n-1) p ≠ 0) →
      ∀ s : ℝ, |s| ≤ d → liftLabel T P F τ g z a d n p s ∈ K)
    (hkern : Kernels z d e C m ψ κ) (ha : ‖a‖ ≤ e)
include hk hkern ha

/-- Support of the signed density.
Closed support in the time variable includes contributions from the
derivative of the clock kernel. -/
theorem iterate_mem {b : ℕ → Label → ℝ} (hb : Active (χ T P F τ g z a d e θ) b m) :
    ∀ x : Label × ℝ,
      Function.uncurry (iterate (χ T P F τ g z a d e θ) b d z a m κ n) x ≠ 0 →
      Function.uncurry (liftLabel T P F τ g z a d n) x ∈ K := by
  rintro ⟨p,s⟩ hx
  obtain ⟨_,hs,hc⟩ := iterate_support hb d z a κ n p s hx
  exact hk a ha p (fun _ => hc _ (by omega)) s
    (closure_minimal (show Function.support κ ⊆ {x | |x| ≤ d} from
      fun x h => hkern.interval x h) (isClosed_le continuous_abs continuous_const) hs)

/-- Support of the angular representation. -/
theorem angular_mem {A : Label → E3}
    (hA : ∀ p, A p ≠ 0 → ∀ i < n, χ T P F τ g z a d e θ i p ≠ 0) :
    ∀ x : Label × ℝ, A x.1 ≠ 0 → κ x.2 ≠ 0 →
      Function.uncurry (liftLabel T P F τ g z a d n) x ∈ K := by
  rintro ⟨p,s⟩ hp hs
  exact hk a ha p (fun _ => hA p hp _ (by omega)) s (hkern.interval _ hs)

end Transport
end Flows.Billiards3D.Front.Rotation
