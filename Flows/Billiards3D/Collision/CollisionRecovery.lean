import Flows.Billiards3D.Collision.CollisionBlocks
import Flows.Billiards3D.Collision.Collision

/-! # CollisionRecovery -/

open Billiard3D MeasureTheory Set
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- Multiply a section measure by the given density and
divide by the integral taken before multiplication. -/
noncomputable def weighted (ν : Measure (E3 × E3)) (g : E3 × E3 → ℝ) :=
  ENNReal.ofReal (∫ x, g x ∂ν)⁻¹ • ν.withDensity (fun x => ENNReal.ofReal (g x))

/-- On one projected graph the exponent can be decreased at unit scale. -/
theorem restrict_lip (h : T.Adm P) {ℓ : StdPair} (hp : T.IsPair P ℓ)
    {g : E3 × E3 → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ x ∈ T.Sigma P.sf, 0 ≤ g x ∧ g x ≤ 1)
    (hl : ∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ H * ‖x - y‖)
    (ξ : E2) (hξ : ξ ∈ ℓ.D) (ζ : E2) (hζ : ζ ∈ ℓ.D) :
    |g (T.xf P.sf ℓ.toStdGraph ξ) - g (T.xf P.sf ℓ.toStdGraph ζ)| ≤
      H * P.Kf ^ P.γ * ‖ℓ.pos ξ - ℓ.pos ζ‖ ^ P.γ := by
  have hx := (hp.flat_point h hξ).2.2.1
  have hy := (hp.flat_point h hζ).2.2.1
  let x := T.xf P.sf ℓ.toStdGraph ξ
  let y := T.xf P.sf ℓ.toStdGraph ζ
  have hH₀ := zero_lt_one.trans_le hH
  have hK := zero_lt_one.trans_le P.one_le_Kf
  calc
    _ ≤ H * ‖x - y‖ ^ P.γ := by
      rcases le_total ‖x - y‖ 1 with ht | ht
      · refine (hl x hx y hy).trans (mul_le_mul_of_nonneg_left ?_ hH₀.le)
        exact Real.self_le_rpow_of_le_one (norm_nonneg _) ht (by linarith [P.γ_lt])
      · have h₁ := hb x hx
        have h₂ := hb y hy
        have h₃ := one_le_mul_of_one_le_of_one_le hH (Real.one_le_rpow ht P.γ_pos.le)
        change |g x - g y| ≤ _
        rw [abs_le]
        constructor <;> linarith
    _ ≤ H * (P.Kf * ‖ℓ.pos ξ - ℓ.pos ζ‖) ^ P.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        ((hp.hasPast h).norm_xf_sub_le h hp.std.isGen hξ hζ) P.γ_pos.le) hH₀.le
    _ = _ := by rw [Real.mul_rpow hK.le (norm_nonneg _), mul_assoc]

/-- Weighting the projected family agrees with weighting every graph. -/
theorem family_weight (h : T.Adm P) {G : Coll} (hp : ∀ i, T.IsPair P (G.pair i))
    {g : E3 × E3 → ℝ} (hg : Measurable g) :
    (T.flatMeasColl P.sf G).withDensity (fun x => ENNReal.ofReal (g x)) =
      T.wMeas P G (fun i ξ => g (T.xf P.sf (G.pair i).toStdGraph ξ)) := by
  rw [Table.flatMeasColl, withDensity_sum, Table.wMeas]
  congr 1
  funext i
  rw [withDensity_smul_measure, (hp i).flatW_eq h hg (fun _ _ => rfl)]

/-- The residual time propagates the family once the complete blocks end. -/
theorem residual (h : T.Setup P w k₀ C₀ B Nc) {ν : Measure (E3 × E3)} {r j : ℕ}
    (hν : ν ∈ T.cls P w B Nc r) (hj : k₀ ≤ j) :
    Measure.map (T.Fb P.sf)^[r * Nc + j] ν ∈ T.cls P w B Nc 0 := by
  obtain ⟨G, hG, hp, he⟩ := hν.2.2
  rw [h.adm.map_iterate_add hν.2.1, he]
  exact Table.map_mem_cls_zero h.adm h.evolves h.one_le_k₀ h.C₀_pos h.B_ge Nc hj
    (family_mem_zero h.adm G hG hp Nc)

/-- Lemma 20.5(iii) for every sufficiently large collision count.
Only the values on the lifted section enter the bounds. -/
theorem recovery (h : T.Setup P w k₀ C₀ B Nc) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ν : Measure (E3 × E3)), ν ∈ T.cls P w B Nc 0 →
      ∀ (g : E3 × E3 → ℝ) (H ε : ℝ), Measurable g → 1 ≤ H → 0 < ε →
      (∀ x ∈ T.Sigma P.sf, ε ≤ g x ∧ g x ≤ 1) →
      (∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |g x - g y| ≤ H * ‖x - y‖) →
      ∀ n : ℕ, C * (1 + Real.log H + Real.log ε⁻¹) ≤ n →
        Measure.map (T.Fb P.sf)^[n] (weighted ν g) ∈ T.cls P w B Nc 0 := by
  obtain ⟨R, hR, reg⟩ := h.regular
  obtain ⟨K, hK, hk⟩ := T.exists_pos_le_xf P.toTableConst P.a_pos P.b_pos
  let A := max 1 B
  have hA : 1 ≤ A := le_max_left _ _
  have hkf := Real.one_le_rpow P.one_le_Kf P.γ_pos.le
  have hd := one_le_mul_of_one_le_of_one_le hA
    (one_le_mul_of_one_le_of_one_le hkf (Real.one_le_rpow hK P.γ_pos.le))
  obtain ⟨C, hc, blk⟩ := blocks (k := k₀) hR hd (h.one_le_k₀.trans h.Nc_ge)
  refine ⟨C, hc, ?_⟩
  intro ν hν g H ε hg hH hε hb hl n hn
  have := hν.1
  have b := hν.2.1.mono hb
  have hi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1 <|
    b.mono fun _ hx => by rw [Real.norm_eq_abs, abs_of_pos (hε.trans_le hx.1)]; exact hx.2
  let m := ∫ x, g x ∂ν
  have hm : ε ≤ m := by
    simpa using integral_mono_ae (integrable_const ε) hi (b.mono fun _ hx => hx.1)
  have hm₀ := hε.trans_le hm
  have he : ε ≤ 1 := by obtain ⟨_, hx, hy⟩ := b.exists; exact hx.trans hy
  obtain ⟨r, j, hr, hj, rfl⟩ := blk H ε m hH hε he hm n hn
  refine residual h (r := r) ?_ hj
  obtain ⟨G, hG, hp, heq⟩ := hν.2.2
  rw [zero_mul, Function.iterate_zero, Measure.map_id] at heq
  let d := fun i ξ => g (T.xf P.sf (G.pair i).toStdGraph ξ)
  have hmass : T.wMeas P G d univ = ENNReal.ofReal m := by
    unfold d m
    rw [← family_weight h.adm hp hg, ← heq, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal hi
        (b.mono fun _ hx => hε.le.trans hx.1)]
  change ENNReal.ofReal m⁻¹ • ν.withDensity _ ∈ _
  rw [heq, family_weight h.adm hp hg]
  refine reg.mem h.adm hG.toIsGenFamily hp (d := d) (m := m) hA
    (C := 1) le_rfl (one_le_mul_of_one_le_of_one_le hH hkf) hK hε he hm₀
    (fun i => hk P _ rfl rfl rfl h.adm (hp i))
    (hG.W_le.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_comm P.δ⁻¹]
      exact mul_le_mul_of_nonneg_right
        (le_max_right _ _) (inv_nonneg.mpr P.δ_pos.le))))
    (fun i ξ hξ => hb _ ((hp i).flat_point h.adm hξ).2.2.1)
    (fun i => restrict_lip h.adm (hp i) hH (fun x hx =>
      ⟨hε.le.trans (hb x hx).1, (hb x hx).2⟩) hl) hmass ?_
  rw [inv_one, one_mul, one_mul]
  convert hr using 4
  ring

end Flows.Billiards3D.Collision
