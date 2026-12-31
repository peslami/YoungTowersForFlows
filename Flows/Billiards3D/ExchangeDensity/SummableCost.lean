import Flows.Billiards3D.Minimizers.WeightedBounds
import Flows.Billiards3D.Exchange.LogEnds

/-! # Uniform distortion budgets on closed half words

Only the two orbits matching on the half under consideration enter the comparison.
At the split both endpoints are counted. At the last collision the velocity is
the outgoing velocity of the regular extension.
-/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature
variable {T : Table} {c D s α : ℝ}

/-- The lower incidence estimate and the weighted errors on a matched lift. -/
def CostInput (w x : Orbit T) (c D s α : ℝ) (i : ℤ) : Prop :=
  w.ball i = x.ball i ∧
  c * scale (α/2) i ≤ min (w.cosine i) (x.cosine i) ∧
  w.cosine i * ‖x.q i - w.q i‖^2 ≤ (D * scale s i)^2 ∧
  ‖x.v i - w.v i‖ ≤ D * scale s i

/-- The weighted position costs one square root of the inverse incidence.
The distortion factor accounts for three additional powers. -/
theorem CostInput.cost_bound {w x : Orbit T} {i : ℤ}
    (h : CostInput w x c D s α i) (hc : 0 < c) (hD : 0 < D) :
    cost w x i ≤ (2*D / (√c)^7) * scale (s-7*α/4) i := by
  obtain ⟨he,hc₁,hp,hv⟩ := h
  let g := √c * scale (α/4) i
  have hg : 0 < g := mul_pos (sqrt_pos.mpr hc) (scale_pos _ _)
  have hsq : g^2 = c * scale (α/2) i := by
    unfold g scale
    rw [mul_pow, sq_sqrt hc.le, sq, ← exp_add]
    congr 2
    ring
  rw [← hsq] at hc₁
  have hgw := hc₁.trans (min_le_left _ _)
  have h₁ : g ≤ 1 := by nlinarith only [hgw,w.cosine_le_one i]
  have hs := scale_pos s i
  have hq : g * ‖x.q i - w.q i‖ ≤ D * scale s i := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hgw (sq_nonneg _)).trans hp
  have ha : g * gap w x i ≤ 2 * D * scale s i := by
    rw [gap,dq,Orbit.radial,Orbit.radial,he,sub_sub_sub_cancel_right,dv,mul_add]
    have hv' := (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hv
    linarith only [hq,hv']
  have hi : inverseCos w x i ≤ (g^2)⁻¹ :=
    by simpa only [inverseCos,one_div] using one_div_le_one_div_of_le (pow_pos hg 2) hc₁
  calc
    cost w x i ≤ ((g^2)⁻¹)^3 * gap w x i := by
      apply mul_le_mul_of_nonneg_right _ (gap_nonneg _ _ _)
      exact pow_le_pow_left₀ (zero_le_one.trans (inverseCos_one _ _ _)) hi 3
    _ = g * gap w x i / g^7 := by field_simp
    _ ≤ 2 * D * scale s i / g^7 := div_le_div_of_nonneg_right ha (by positivity)
    _ = _ := by
      unfold g scale
      rw [mul_pow,← exp_nat_mul]
      rw [show -(s-7*α/4) * |(i:ℝ)| = -s*|(i:ℝ)| - (↑(7:ℕ):ℝ) * (-(α/4)*|(i:ℝ)|) by
        norm_num; ring, exp_sub]
      ring

/-- A common depth-independent bound for the errors in either direction. -/
theorem summable_cost (hc : 0 < c) (hD : 0 < D) (_ha : 0 < α) (hs : 7*α/4 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w x : Orbit T) (n : ℕ),
      ((∀ i ∈ Icc (-(n:ℤ)) 0, CostInput w x c D s α i) →
        ∑ j ∈ Finset.range (n+1), cost w x (-(n:ℤ)+j) ≤ B) ∧
      ((∀ i ∈ Icc 0 (n:ℤ), CostInput w x c D s α i) →
        ∑ j ∈ Finset.range (n+1), cost w x (j:ℤ) ≤ B) := by
  have hE : 0 < 2*D / (√c)^7 := by positivity
  have hσ := sub_pos.mpr hs
  refine ⟨_,envelope_pos hσ hE 0,fun w x n => ⟨?_,?_⟩⟩
  · intro h
    apply sum_decay_reverse hσ hE
    intro j hj
    have he : |((-(n:ℤ)+(j:ℤ) : ℤ) : ℝ)| = ((n-j:ℕ) : ℝ) := by
      rw [abs_of_nonpos (by exact_mod_cast (show -(n:ℤ)+j ≤ 0 by omega))]
      push_cast [Nat.cast_sub hj]
      ring
    simpa only [scale,he,Nat.cast_zero,zero_add] using
      (h (-(n:ℤ)+j) ⟨by omega,by omega⟩).cost_bound hc hD
  intro h
  apply sum_decay hσ hE
  intro j hj
  simpa only [scale,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),
    Nat.cast_zero,zero_add] using (h (j:ℤ) ⟨by omega,by omega⟩).cost_bound hc hD

end Flows.Billiards3D.Section.Polygon
end
