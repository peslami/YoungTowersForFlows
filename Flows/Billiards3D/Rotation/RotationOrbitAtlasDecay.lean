import Flows.Billiards3D.Transport.TransportBlock
import Flows.Billiards3D.Transport.PartsDecay
import Flows.Billiards3D.Transport.WeakKernel

/-! # Angular decay in terminal coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

variable {D : Disk} {U : Bounds} {l : ℝ} {k i : ℕ} {m : StdPair}
    {ψ : E2 → E2} {x y : E2}

/-- Angular recurrence on the same coordinates.
All earlier angular maps use the same terminal parameter. -/
theorem angle_vector (D : Disk) (l : ℝ) (ψ : E2 → E2) (k : ℕ) :
    Chart.vector (fun i y => D.N i (ψ y,l)) (vertical D.F D.g D.a l ∘ ψ) k =
      fun y => D.angle k (ψ y,l) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Chart.vector,ih]; rfl

/-- Uniform angular decay on a regular chart.
The exceptional set is null for area in the terminal coordinates. -/
theorem block_decay (U : Bounds) {L : ℝ} (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
      ∀ {k : ℕ} {ψ : E2 → E2} {V : Set E2}, D.Block U L l k ψ V →
      ∀ᵐ x ∂volume, x ∈ V →
        DifferentiableAt ℝ (fun y => D.angle k (ψ y,l)) x ∧
          ‖D.angle k (ψ x,l)‖ + ‖fderiv ℝ (fun y => D.angle k (ψ y,l)) x‖ ≤
            B*D.e*Angular.factor U.Q^k := by
  let R := max L (max U.L (1+U.M))
  have hl₀ : L ≤ R := le_max_left _ _
  have hl₁ : U.L ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hl₂ : 1+U.M ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hν : U.P.νs U.P.a ∈ Ico (0:ℝ) 1 :=
    ⟨(U.P.νs_pos U.P.a_pos).le,U.P.νs_lt_one U.P.a_pos⟩
  obtain ⟨B,hB,hb⟩ := Chart.branch_decay U.T U.Q (hL.trans hl₀) hν
  refine ⟨B,hB,?_⟩
  intro D h l hl k ψ V g
  filter_upwards [hb V k (fun i y => D.N i (ψ y,l)) g.domain
    (g.impact h hl hl₀ hL)] with x hx
  intro hv
  have hu : ψ x ∈ ball D.z D.δ := (g.retained x hv).1
  obtain ⟨hd,S,hS,hs⟩ := (g.chart x hv).lip
  have hp : LipschitzOnWith ⟨1+U.M,add_nonneg zero_le_one U.nonneg.2.1⟩ ψ S :=
    LipschitzOnWith.of_dist_le_mul hs
  have hm : ‖fderiv ℝ ψ x‖ ≤ 1+U.M := norm_fderiv_le_of_lipschitzOn ℝ hS hp
  have ha := (h.inside (p := (ψ x,l)) hl).le.trans (h.aperture.2.trans h.radius.2)
  have he := hx hv D.F D.g ψ D.a l ((h.regular.smooth _ hu).1.differentiableAt one_ne_zero)
    ((h.regular.bound _ hu).trans hl₁) hd (hm.trans hl₂)
    (Rotation.inside (h.regular.small _ hu) ha)
  dsimp only at he
  rw [angle_vector] at he
  rw [mul_assoc]
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.tilt (pow_nonneg (Angular.factor_mem U.Q).1.le _)) hB)⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
