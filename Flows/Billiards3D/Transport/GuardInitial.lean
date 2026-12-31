import Flows.Billiards3D.Transport.GuardPlane

/-! # A two-sided strip estimate on an initial front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table Gradient Collision
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {ξ : E2} {i : Fin T.k} {z : Fin 3 → ℤ}

/-- Loss at the first section.
A shift along each straight flight sends the front to the plane.
Only the location of the forward grazing strip enters the estimate. -/
theorem initial_loss (hT : T.Adm P) (ha : Small T P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, P.IsStdPairOf T ℓ → ∀ σ ∈ Ioc (0:ℝ) (1/2),
      2*σ ≤ 3/4*T.rmin^2 → ∀ (X : E2 → Phase),
      (∀ ξ ∈ ℓ.D, ∃ t : ℝ, |t| ≤ P.sf ∧ X ξ = flow0 t (ℓ.phase ξ)) →
      (∀ ξ ∈ ℓ.D, ∀ i z, -P.sf/2 ≤ -tanS (T.ctr i z) (X ξ) →
        |tanH (T.ctr i z) (T.radius i) (X ξ)| ≤ 2*σ →
          2*P.sf < -tanS (T.ctr i z) (X ξ)) →
      ℓ.chartMeas {ξ | globalCut T P σ (X ξ) ≠ 1} ≤ ENNReal.ofReal (C*σ*ℓ.bdry) := by
  obtain ⟨K,hK,h⟩ := regular_slab hT ha
  refine ⟨2*K,by positivity,?_⟩
  intro ℓ hp σ hσ hr X hx hahead
  rw [show 2*K*σ = K*(2*σ) by ring]
  apply h ℓ hp _ (mul_pos two_pos hσ.1)
  intro ξ hξ hcut
  obtain ⟨t,ht,he⟩ := hx ξ hξ
  have hn : ∃ b, factor T P σ b (X ξ) ≠ 1 := by
    by_contra! h
    apply hcut
    rw [globalCut_eq (S := ∅) (fun b hb => (hb (h b)).elim)]
    simp [cut]
  obtain ⟨b,hb⟩ := hn
  obtain ⟨hh,hs,_⟩ := removed hσ.1 hb
  have h₁ := hahead ξ hξ b.1 b.2 (by linarith [P.sf_pos]) hh.le
  rw [he] at hb h₁
  have hv : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  obtain ⟨hl,hg,hu⟩ := plane_local hT ht hv hσ hb h₁
  exact ⟨b.1,b.2,hl,hg,initial_gradient hp hξ hr hg hu⟩

end Flows.Billiards3D.Front.Guard
