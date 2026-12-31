import Flows.Billiards3D.TangentDirections.PencilProduct
import Flows.Billiards3D.Tangencies.ContactSheet
/-! # Propagation of the transverse-line exclusion through a limit orbit -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

def NoMore (T : Table) (y : X) : Prop :=
  ∀ w : List (Label T), ∀ c : Label T, ∀ l : ℝ, 0 < l → Regular l (w.map wall) y →
    l ≤ -tanS (T.ctr c.1 c.2) (route (w.map wall) y) →
    tanH (T.ctr c.1 c.2) (T.radius c.1) (route (w.map wall) y) ≠ 0

theorem smaller {l m : ℝ} {y : X} {w : Walls} (h : Regular l w y) (hm : m ≤ l) :
    Regular m w y := by
  induction h with
  | nil x => exact .nil x
  | step h hr hi ht _ ih => exact .step h hr hi (hm.trans ht) ih

theorem NoMore.after {y : X} (h : NoMore T y)
    (hit : Hit (T.ctr b.1 b.2) (T.radius b.1) y) (ht : 0 < hit.τ)
    (hi : ⟪y.2,hit.normal⟫ < 0) : NoMore T (advance (wall b) y) := by
  intro w c l hl hw he
  exact h (b::w) c (min l hit.τ) (lt_min hl ht)
    (.step hit (T.radius_pos _) hi (min_le_right _ _) (smaller hw (min_le_left _ _)))
    ((min_le_left _ _).trans he)

theorem NoMore.excludes {y : X} (h : NoMore T y) (hp : ‖y.2‖ = 1) (ht : 0 < t)
    (hc : ‖y.1 + t • y.2 - T.ctr b.1 b.2‖ = T.radius b.1)
    (hg : ⟪y.2,y.1 + t • y.2 - T.ctr b.1 b.2⟫ = 0) : False := by
  let hit : Hit (T.ctr b.1 b.2) (T.radius b.1) y :=
    ⟨t,ht.le,hc,by rw [real_inner_smul_right,hg,mul_zero]⟩
  have hi : ⟪y.2,hit.normal⟫ = 0 := by
    rw [Hit.normal,real_inner_smul_right]
    change _ * ⟪y.2,y.1 + t • y.2 - _⟫ = _
    rw [hg,mul_zero]
  have hh := (hit.tangent_iff (T.radius_pos _) hp).1.mp hi
  have he := (hit.tau_explicit (T.radius_pos _) hp).2.1
  rw [tanTau,tanCos,hh,neg_zero,sqrt_zero,mul_zero,mul_zero,sub_zero] at he
  exact h [] b t ht (.nil _) he.le hh

namespace Converges
theorem later_free (h : Converges a x z)
    (hn : NoMore T (flow0 t (state x i))) (he : t < length x i) :
    NoMore T (state x (i+1)) := by
  let b := z (i+1)
  let y := flow0 t (state x i)
  let u := length x i - t
  have hu : 0 < u := sub_pos.mpr he
  have hy : y.1 + u • y.2 = x (i+1) := by
    change x i + t • velocity x i + _ • velocity x i = _
    rw [add_assoc,← add_smul,show t+u = length x i by unfold u;ring,← flight (h.positive i)]
  have hs := h.sphere (i+1)
  have hh : ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ 0 := by
    apply le_of_tendsto' ((h.direction i).inner (h.normal (i+1)))
    intro n
    rw [(a n).incoming_cosine]
    exact neg_nonpos.mpr ((a n).cosine_pos _).le
  have hi : ⟪velocity x i,T.nrm (x (i+1))⟫ < 0 := by
    apply lt_of_le_of_ne hh
    intro hz
    rw [Table.nrm_eq hs,real_inner_smul_right] at hz
    have hg := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (T.radius_pos _).ne')
    exact hn.excludes (velocity_unit (h.positive i)) hu (b:=b)
      (by rw [hy];exact hs) (by rw [hy];exact hg)
  let hit : Hit (T.ctr b.1 b.2) (T.radius b.1) y :=
    ⟨u,hu.le,by rw [hy]; exact hs,by rw [hy]; rwa [Table.nrm_eq hs] at hh⟩
  have hnrm : hit.normal = T.nrm (x (i+1)) := by
    rw [Table.nrm_eq hs,Hit.normal,Hit.point]; exact congrArg (fun q => (T.radius b.1)⁻¹ •
      (q - T.ctr b.1 b.2)) hy
  have hneg : ⟪y.2,hit.normal⟫ < 0 := hnrm.symm ▸ hi
  have eq : advance (wall b) y = state x (i+1) := by
    apply Prod.ext
    · change colPoint (T.ctr b.1 b.2) (T.radius b.1) y = x (i+1)
      unfold colPoint
      rw [← hit.τ_eq_colTime (T.radius_pos _) (norm_ne_zero_iff.mp
        ((show ‖y.2‖ = 1 from velocity_unit (h.positive i)).trans_ne one_ne_zero))]
      exact hy
    · rw [wall,reflected hit (T.radius_pos _) hneg,hnrm]
      exact (h.reflection i).symm
  rw [← eq]
  exact hn.after hit hu hneg
end Converges
end Flows.Billiards3D.Section.Polygon
end
