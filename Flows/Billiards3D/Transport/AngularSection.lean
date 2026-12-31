import Flows.Billiards3D.Transport.AngularCoefficients

/-! # The angular derivative on the shifted section -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular


variable {P : Params} {o : E3} {x y : E3 × E3} {r : ℝ} {K J : End3}

/-- Collision data from an incoming ray. -/
def ray (P : Params) (j : Hit o r x) (K : End3) : Reflection.State :=
  ((j.normal,x.2,j.τ,P.sf),K)

/-- Uniform contraction of transverse variations. -/
def factor (P : Params) := (1 + P.sf * P.a)⁻¹

/-- Strict contraction. -/
theorem factor_mem (P : Params) : factor P ∈ Ioo (0:ℝ) 1 := by
  have := P.sf_pos
  have := P.a_pos
  unfold factor
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))⟩

/-- Admissible ray. -/
theorem ray_mem (j : Hit o r x) (hr : 0 < r) (hp : ‖x.2‖ = 1)
    (ht : j.τ ∈ Icc P.sf P.τmax) (hk : ‖K‖ ≤ P.Z)
    (hK : ∀ v, 0 ≤ ⟪v,K v⟫) : ray P j K ∈ Reflection.domain P := by
  refine ⟨⟨⟨⟨?_,?_,ht,le_rfl,ht.1.trans ht.2⟩,?_⟩,
    neg_nonneg.mpr j.inner_normal_nonpos⟩,hK⟩
  · simpa only [ray,Metric.mem_sphere,dist_zero_right] using j.norm_normal hr
  · simpa only [ray,Metric.mem_sphere,dist_zero_right] using hp
  · exact (dist_zero_right K).le.trans hk

/-- For Lemma 22.8. One collision at fixed elapsed time.
The input may start on the shifted section or the initial plane. -/
theorem one_step (j : Hit o r x) (hr : 0 < r) (hp : ‖x.2‖ = 1)
    (hi : ⟪x.2,j.normal⟫ < 0) (ht : j.τ ∈ Icc P.sf P.τmax)
    (hsym : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K x.2 = 0)
    (hK : ∀ v, ⟪v,x.2⟫ = 0 → P.a * ‖v‖^2 ≤ ⟪v,K v⟫) :
    let N := normal r⁻¹ j.normal x.2 j.τ P.sf K
    let D := fderiv ℝ (flowOne o r (j.τ+P.sf)) x
    ‖N‖ ≤ factor P ∧ ∀ w, ⟪w,x.2⟫ = 0 →
      let b := tangent r⁻¹ j.normal x.2 j.τ P.sf K w
      D (0,w) = D (b,K b) + (0,N w) ∧
      ‖b‖ ≤ (P.τmax+P.sf)*‖w‖ ∧ ⟪b,x.2⟫ = 0 ∧ ⟪N w,j.pout⟫ = 0 := by
  intro N D
  have hn := j.norm_normal hr
  have hk := (inv_pos.mpr hr).le
  have hs := P.sf_pos.le
  have ha := P.a_pos.le
  obtain ⟨h₁,h₂⟩ := transverse (K := K) hp hn hi hk j.τ_nonneg hs ha hsym hz hK
  refine ⟨h₁.trans (inv_anti₀ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right ht.1 ha) _)),?_⟩
  intro w hw b
  obtain ⟨hu,hv,_⟩ := norm_normalMap_le (B := (K : Mat)) hn hp hi hk j.τ_nonneg hs ha hsym hz hK
  obtain ⟨hd,hb,_⟩ := through_hit (K := K) j hr hp hi hs ha hsym hz hK hw
  refine ⟨?_,hb.trans (by gcongr; exact ht.2),
    (perpendicular (K := K) hn hp hi.ne hu hv hsym hz hw).2,h₂ w⟩
  unfold N
  rw [act hw]
  exact hd

end Flows.Billiards3D.Front.Angular
