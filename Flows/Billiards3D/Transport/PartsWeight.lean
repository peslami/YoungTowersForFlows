import Flows.Billiards3D.Transport.PartsContraction
import Flows.Billiards3D.Rotation.RotationDensity

/-! # Carrying the plane area factor through a sequence of cuts -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

open Rotation
variable {C a b L σ : ℝ} {c w : E2 → ℝ}

/-- A positive Lipschitz weight pulled back from the original front. -/
theorem Distorted.weight (h : Distorted T P ℓ m t C ψ c)
    (hT : T.Adm P) (hl : T.IsPre P ℓ) (hd : T.Descends P ℓ t m)
    (hm : P.IsGenStdPairOf T m) (hw : Weight ℓ.D w a b L) (ha : 0 < a) (hL : 0 ≤ L) :
    let W := w ∘ ψ
    ∀ᵐ u ∂volume, u ∈ m.D → 0 < W u ∧ DifferentiableAt ℝ W u ∧
      ∀ v : E2, |fderiv ℝ W u v / W u| ≤ 2*L/a * ‖v‖ := by
  intro W
  have hf : LipschitzOnWith ⟨2*L,by positivity⟩ W m.D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq,dist_eq_norm]
    exact (hw.lip _ (h.mem _ hu) _ (h.mem _ hv)).trans
      ((mul_le_mul_of_nonneg_left (h.coord_bound hT hl hd hm hu hv) hL).trans
        (le_of_eq (by change L*(2*‖u-v‖) = 2*L*‖u-v‖; ring)))
  filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with u hu
  intro hx
  have hv := hm.graph.mem_nhds hx
  have hb : a ≤ W u := hw.lower _ (h.mem _ hx)
  have hp := ha.trans_le hb
  refine ⟨hp,(hu hx).differentiableAt hv,fun v => ?_⟩
  rw [abs_div,abs_of_pos hp,← Real.norm_eq_abs]
  have h₁ : ‖fderiv ℝ W u‖ ≤ 2*L := norm_fderiv_le_of_lipschitzOn ℝ hv hf
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (((fderiv ℝ W u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) ha hb

/-- Relative derivative of the product of two positive densities. -/
theorem relative_product {f g : E2 → ℝ} (hf : DifferentiableAt ℝ f u)
    (hg : DifferentiableAt ℝ g u) (h₁ : 0 < f u) (h₂ : 0 < g u) (v : E2) :
    fderiv ℝ (f*g) u v / (f*g) u =
      fderiv ℝ f u v / f u + fderiv ℝ g u v / g u := by
  rw [fderiv_mul hf hg,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,Pi.mul_apply]
  field_simp
  ring

end Flows.Billiards3D.Front.Angular.Jacobian
