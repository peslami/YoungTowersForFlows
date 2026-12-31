import Flows.Billiards3D.Transport.TransportChange

/-! # Local regularity of the complete area Jacobian -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open Angular.Jacobian
variable {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {q p : E2 → E3} {z a u : E2}
    {m : StdPair} {d δ L M H B C : ℝ} {ψ : E2 → E2} {c : E2 → ℝ}
    {O : E3 ≃ₗᵢ[ℝ] E3}

open History
variable {ℓ : StdPair}

/-- Variation of the Jacobian inside each timed descendant. -/
theorem jac_descendant (hm : T.IsPair P m) (hψ : Distorted T P ℓ m t C ψ c)
    (hu : u ∈ m.D) : LocalLip (jac ψ) u := by
  have hg := hm.std.isGen.graph
  let σ := min 1 (c u/2)
  have hp := hψ.pos _ hu
  have hσ : σ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos hp),min_le_left _ _⟩
  have hv := hg.mem_nhds hu
  have hlog : LocalLip (logJac ψ) u := by
    let S := {v ∈ m.D | σ ≤ c v}
    have h₁ : σ < c u := (min_le_right _ _).trans_lt (half_lt_self hp)
    have h₂ : 0 ≤ |C|/σ := div_nonneg (abs_nonneg C) hσ.1.le
    refine ⟨S,inter_mem hv (((hψ.incidence u hu).continuousAt hv).eventually (le_mem_nhds h₁)),
      ⟨|C|/σ*2,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    apply (hψ.distortion σ hσ _ hx.1 _ hy.1 hx.2 hy.2).trans
    change _ ≤ |C|/σ*2*‖x-y‖
    rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) hσ.1.le)
      ((hg.smallLeaf P.a_pos.le).norm_pos_sub_le hy.1 hx.1) (norm_nonneg _) h₂
  apply ((of_c1 (Real.contDiff_exp.contDiffAt (x := logJac ψ u))).comp hlog).congr
  filter_upwards [hv] with v hv'
  exact Real.exp_log (abs_pos.mpr (hψ.det v hv'))

/-- Variation after the additional plane projection. -/
theorem jac_composite {Y : E2 → E2} {a b : ℝ}
    (hm : T.IsPair P m) (hψ : Distorted T P ℓ m t C ψ c)
    (hℓ : IsOpen ℓ.D) (hy : ∀ y ∈ ℓ.D, DifferentiableAt ℝ Y y) (hw : Weight ℓ.D (jac Y) a b L)
    (hu : u ∈ m.D) : LocalLip (jac (Y ∘ ψ)) u := by
  have hg := hm.std.isGen.graph
  have h₁ : LocalLip (jac Y) (ψ u) := by
    refine ⟨ℓ.D,?_,⟨|L|,abs_nonneg _⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    · exact hℓ.mem_nhds (hψ.mem _ hu)
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    exact (hw.lip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) := by fun_prop
  apply ((of_c1 hc.contDiffAt).comp ((h₁.comp (of_c1 (hψ.smooth u hu))).pair
    (jac_descendant hm hψ hu))).congr
  filter_upwards [hg.mem_nhds hu] with v hv
  change |(fderiv ℝ Y (ψ v)).det| * |(fderiv ℝ ψ v).det| = |(fderiv ℝ (Y ∘ ψ) v).det|
  rw [det_comp (hy _ (hψ.mem v hv)) ((hψ.smooth _ hv).differentiableAt one_ne_zero),abs_mul]

end Flows.Billiards3D.Front.Rotation.Transport
