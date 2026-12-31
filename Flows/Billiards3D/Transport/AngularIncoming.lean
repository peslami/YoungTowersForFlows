import Flows.Billiards3D.Transport.AngularPosition

/-! # Derivatives in coordinates on the incoming front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular


open Reflection

variable {u : E2} {r L R : ℝ}

/-- Root cost. -/
theorem root_cost {q p : E2 → E3} {o : E3} (hr : 0 < r)
    (j : Hit o r (q u,p u)) (hi : ⟪p u,j.normal⟫ < 0)
    (hq : DifferentiableAt ℝ q u) (hp : DifferentiableAt ℝ p u)
    (hq' : ‖fderiv ℝ q u‖ ≤ L) (hp' : ‖fderiv ℝ p u‖ ≤ L)
    (ht : j.τ ≤ R) :
    let f := fun v => colTime o r (q v,p v)
    DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ (1+R)*L/(-⟪p u,j.normal⟫) := by
  intro f
  have h := (j.fderiv_colTime hr hi).1.hasFDerivAt.comp u
    (hq.hasFDerivAt.prodMk hp.hasFDerivAt)
  refine ⟨h.differentiableAt,?_⟩
  have hR := j.τ_nonneg.trans ht
  have hL := (norm_nonneg _).trans hq'
  have hc := neg_pos.mpr hi
  rw [show fderiv ℝ f u = _ from h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.comp_apply,(j.fderiv_colTime hr hi).2,Real.norm_eq_abs,abs_div,
    abs_neg,abs_of_neg hi,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [j.norm_normal hr,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg j.τ_nonneg]
  have h1 := ((fderiv ℝ q u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))
  have h2 := ((fderiv ℝ p u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hp' (norm_nonneg _))
  exact (add_le_add h1 (mul_le_mul ht h2 (norm_nonneg _) hR)).trans (le_of_eq (by ring))

/-- Incoming. -/
def incoming (q p : E2 → E3) (K : E2 → End3) (o : E3) (r s : ℝ) (u : E2) : State :=
  let τ := colTime o r (q u,p u)
  ((r⁻¹ • (q u+τ • p u-o),p u,τ,s),K u)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
/-- Incoming bound. -/
theorem incoming_bound {q p : E2 → E3} {o : E3} {K : E2 → End3} (hr : 0 < r)
    (j : Hit o r (q u,p u)) (hi : ⟪p u,j.normal⟫ < 0) (hu : ‖p u‖ = 1)
    (hq : DifferentiableAt ℝ q u) (hp : DifferentiableAt ℝ p u)
    (hk : DifferentiableAt ℝ K u)
    (hq' : ‖fderiv ℝ q u‖ ≤ L) (hp' : ‖fderiv ℝ p u‖ ≤ L)
    (hk' : ‖fderiv ℝ K u‖ ≤ L) (ht : j.τ ≤ R) (s : ℝ) :
    let X := incoming q p K o r s
    DifferentiableAt ℝ X u ∧
    ‖fderiv ℝ X u‖ ≤ ((1+2*r⁻¹)*((1+R)*L))/(-⟪p u,j.normal⟫) := by
  intro X
  let f := fun v => colTime o r (q v,p v)
  have hL := (norm_nonneg _).trans hq'
  have hR := j.τ_nonneg.trans ht
  have hc := neg_pos.mpr hi
  have h0 := abs_real_inner_le_norm (p u) j.normal
  rw [hu,j.norm_normal hr,one_mul,abs_of_neg hi] at h0
  have he : f u = j.τ := (j.τ_eq_colTime hr (norm_ne_zero_iff.mp (by rw [hu]; norm_num))).symm
  obtain ⟨hf,hf'⟩ := root_cost hr j hi hq hp hq' hp' ht
  have hd := (((hq.hasFDerivAt.add (hf.hasFDerivAt.smul hp.hasFDerivAt)).sub_const o).const_smul
    r⁻¹).prodMk (hp.hasFDerivAt.prodMk (hf.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) s u)))
  have hx := hd.prodMk hk.hasFDerivAt
  refine ⟨hx.differentiableAt,?_⟩
  rw [show fderiv ℝ X u = _ from hx.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let D := (1+R)*L/(-⟪p u,j.normal⟫)
  have hD : (1+R)*L ≤ D :=
    (le_div_iff₀ hc).mpr (mul_le_of_le_one_right (by positivity) h0)
  have hd' : L ≤ D := le_trans (by nlinarith) hD
  have hd0 := hL.trans hd'
  have h1 := ((fderiv ℝ q u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))
  have h2 := ((fderiv ℝ p u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hp' (norm_nonneg _))
  have h3 := ((fderiv ℝ K u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))
  have h4 : ‖fderiv ℝ f u v‖ ≤ D*‖v‖ :=
    ((fderiv ℝ f u).le_opNorm v).trans (mul_le_mul_of_nonneg_right hf' (norm_nonneg _))
  rw [mul_div_assoc]
  have hm : D*‖v‖ ≤ (1+2*r⁻¹)*D*‖v‖ := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd0
      (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
  have hm' := (mul_le_mul_of_nonneg_right hd' (norm_nonneg v)).trans hm
  simp only [Prod.norm_def,ContinuousLinearMap.prod_apply,max_le_iff]
  refine ⟨⟨?_,h2.trans hm',h4.trans hm,by simp; positivity⟩,h3.trans hm'⟩
  change ‖r⁻¹ • (fderiv ℝ q u v + (f u • fderiv ℝ p u v + fderiv ℝ f u v • p u))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add h1 (norm_add_le _ _))) (by positivity : 0 ≤ r⁻¹)).trans ?_
  rw [norm_smul,norm_smul,he,Real.norm_eq_abs,abs_of_nonneg j.τ_nonneg,hu,mul_one]
  have H : j.τ*‖fderiv ℝ p u v‖ ≤ R*(L*‖v‖) := mul_le_mul ht h2 (norm_nonneg _) hR
  refine le_trans (b := r⁻¹ * (2*(D*‖v‖))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [H,h4,mul_le_mul_of_nonneg_right hD (norm_nonneg v)]
  · change _ ≤ (1+2*r⁻¹)*D*‖v‖
    nlinarith only [mul_nonneg hd0 (norm_nonneg v)]


set_option maxRecDepth 4096 in
/-- The coefficient at the physical collision. -/
theorem tangent_eq {P : Params} {K : End3} {o : E3} {x : E3 × E3}
    (j : Hit o r x) (hr : 0 < r) (hi : ⟪x.2,j.normal⟫ < 0)
    (hx : ray P j K ∈ Reflection.domain P) :
    ∀ w, coefficient r⁻¹ (ray P j K) w = tangent r⁻¹ j.normal x.2 j.τ P.sf K w :=
  fun w => (matrix_agreement (K := (K : Mat)) (inv_pos.mpr hr) hi hx).2 w

/-- Tangent bound. -/
theorem tangent_bound (P : Params) (hr : 0 < r) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q p : E2 → E3) (K : E2 → End3) (o : E3) (u : E2)
      (j : Hit o r (q u,p u)), ⟪p u,j.normal⟫ < 0 → ‖p u‖ = 1 →
      j.τ ∈ Icc P.sf P.τmax → ‖K u‖ ≤ P.Z → (∀ v, 0 ≤ ⟪v,K u v⟫) →
      DifferentiableAt ℝ q u → DifferentiableAt ℝ p u → DifferentiableAt ℝ K u →
      ‖fderiv ℝ q u‖ ≤ L → ‖fderiv ℝ p u‖ ≤ L → ‖fderiv ℝ K u‖ ≤ L →
      let b := coefficient r⁻¹ ∘ incoming q p K o r P.sf
      (∀ w, b u w = tangent r⁻¹ j.normal (p u) j.τ P.sf (K u) w) ∧
        DifferentiableAt ℝ b u ∧ ‖fderiv ℝ b u‖ ≤ C / (-⟪p u,j.normal⟫) := by
  obtain ⟨C,hC,h⟩ := coefficient_bound P (inv_pos.mpr hr)
  have := P.τmax_pos
  refine ⟨C*((1+2*r⁻¹)*((1+P.τmax)*L)),by positivity,?_⟩
  intro q p K o u j hi hu ht hb hK hq hp hk hq' hp' hk' b
  obtain ⟨hd,he⟩ := incoming_bound hr j hi hu hq hp hk hq' hp' hk' ht.2 P.sf
  have eq : incoming q p K o r P.sf u = ray P j (K u) := by
    unfold incoming ray Hit.normal Hit.point
    rw [j.τ_eq_colTime hr (j.colDisc_pos hr hi).2]
  have hx := ray_mem j hr hu ht hb hK
  refine ⟨?_,h _ _ _ _ (neg_pos.mpr hi) (eq.symm ▸ hx) hd he⟩
  unfold b
  rw [Function.comp_apply,eq]
  exact tangent_eq (P := P) (K := K u) j hr hi hx

end Flows.Billiards3D.Front.Angular
