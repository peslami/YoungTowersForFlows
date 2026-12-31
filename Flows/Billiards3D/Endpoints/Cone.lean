import Billiard3D.Setting.BilliardMeasure
import Flows.Billiards3D.Endpoints.Contact

/-! # Homogeneous extension from the sphere to a cone in ambient space -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

/-- A map of directions extended along rays.
The truncated cone omits its vertex for sets on the unit sphere. -/
def direct (x : E3) := ‖x‖⁻¹ • x
/-- Radial map. -/
def radialMap (g : E3 → E3) (x : E3) := ‖x‖ • g (direct x)
/-- Sector. -/
def sector (s : Set E3) := Metric.ball 0 1 ∩ direct ⁻¹' s

variable {x : E3} {g : E3 → E3} {s : Set E3} {F G : E3 → ℝ≥0∞} {r : ℝ} {c v : E3}

/-- Direct norm. -/
theorem direct_norm (hx : x ≠ 0) : ‖direct x‖ = 1 := by
  rw [direct,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Norm direct. -/
theorem norm_direct (x : E3) : ‖x‖ • direct x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

/-- Norm diff. -/
theorem norm_diff (hx : x ≠ 0) : HasFDerivAt (fun y : E3 => ‖y‖) (innerSL ℝ (direct x)) x := by
  have hd : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x := differentiableAt_id.norm ℝ hx
  have h := hd.hasFDerivAt
  have H := h.mul h
  have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [sq] at hs
  have he := H.unique hs
  convert! h using 1
  ext1 y
  have ht := congrArg (fun A : E3 →L[ℝ] ℝ => A y) he
  simp only [add_apply,smul_apply,innerSL_apply_apply,nsmul_eq_mul,Nat.cast_ofNat,
    smul_eq_mul] at ht
  rw [innerSL_apply_apply,direct,real_inner_smul_left,← div_eq_inv_mul,div_eq_iff (norm_ne_zero_iff.mpr hx)]
  linarith only [ht]

/-- Direct diff. -/
theorem direct_diff (hx : x ≠ 0) : DifferentiableAt ℝ direct x :=
  ((norm_diff hx).differentiableAt.inv (norm_ne_zero_iff.mpr hx)).smul differentiableAt_id

/-- Direct deriv. -/
theorem direct_deriv (hx : x ≠ 0) (y : E3) :
    ‖x‖ • fderiv ℝ direct x y = transverse (direct x) y := by
  have h := (norm_diff hx).smul (direct_diff hx).hasFDerivAt
  have he : (fun y : E3 => ‖y‖) • direct = id := funext norm_direct
  rw [he] at h
  have ht := congrArg (fun A : Op => A y) (h.unique (hasFDerivAt_id _))
  exact eq_sub_of_add_eq ht

/-- Ambient derivative of the homogeneous extension. -/
theorem radial_deriv (hx : x ≠ 0) (hg : DifferentiableAt ℝ g (direct x)) :
    HasFDerivAt (radialMap g)
      (expand (direct x) (g (direct x)) (fderiv ℝ g (direct x))) x := by
  have h := (norm_diff hx).smul (hg.hasFDerivAt.comp x (direct_diff hx).hasFDerivAt)
  change HasFDerivAt ((fun y : E3 => ‖y‖) • (g ∘ direct)) _ x
  convert! h using 1
  ext1 y
  rw [expand_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ← map_smul,direct_deriv hx,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  rfl

/-- Sector measurable. -/
theorem sector_measurable (hs : MeasurableSet s) : MeasurableSet (sector s) :=
  measurableSet_ball.inter (hs.preimage (by unfold direct; fun_prop))

/-- Sector ne. -/
theorem sector_ne (hu : ∀ v ∈ s, ‖v‖ = 1) (hx : x ∈ sector s) : x ≠ 0 := by
  rintro rfl
  have h := hu _ hx.2
  simp [direct] at h

/-- Radial norm. -/
theorem radial_norm (hv : ‖g (direct x)‖ = 1) : ‖radialMap g x‖ = ‖x‖ := by
  rw [radialMap,norm_smul,hv,mul_one,norm_norm]

/-- Direct radial. -/
theorem direct_radial (hx : x ≠ 0) (hv : ‖g (direct x)‖ = 1) :
    direct (radialMap g x) = g (direct x) := by
  rw [direct,radial_norm hv,radialMap,inv_smul_smul₀ (norm_ne_zero_iff.mpr hx)]

/-- Radial inj. -/
theorem radial_inj (hu : ∀ v ∈ s, ‖v‖ = 1) (hv : ∀ v ∈ s, ‖g v‖ = 1)
    (hi : InjOn g s) : InjOn (radialMap g) (sector s) := by
  intro x hx y hy he
  have h₁ := congrArg norm he
  rw [radial_norm (hv _ hx.2),radial_norm (hv _ hy.2)] at h₁
  have h₂ := congrArg direct he
  rw [direct_radial (sector_ne hu hx) (hv _ hx.2),direct_radial (sector_ne hu hy) (hv _ hy.2)] at h₂
  exact (norm_direct x).symm.trans ((congrArg₂ (· • ·) h₁ (hi hx.2 hy.2 h₂)).trans (norm_direct y))

/-- Radial image. -/
theorem radial_image (hu : ∀ v ∈ s, ‖v‖ = 1) (hv : ∀ v ∈ s, ‖g v‖ = 1) :
    radialMap g '' sector s = sector (g '' s) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,direct x,hx.2,(direct_radial (sector_ne hu hx) (hv _ hx.2)).symm⟩
    rw [mem_ball_zero_iff,radial_norm (hv _ hx.2)]
    exact mem_ball_zero_iff.mp hx.1
  intro hy
  have h₀ := sector_ne (s := g '' s) (by rintro _ ⟨x,hx,rfl⟩; exact hv _ hx) hy
  obtain ⟨v,hv',he⟩ := hy.2
  have h₁ : ‖‖y‖ • v‖ = ‖y‖ := by rw [norm_smul,hu v hv',mul_one,norm_norm]
  have h₂ : direct (‖y‖ • v) = v := by
    rw [direct,h₁,inv_smul_smul₀ (norm_ne_zero_iff.mpr h₀)]
  refine ⟨‖y‖ • v,⟨?_,show direct _ ∈ s by rw [h₂]; exact hv'⟩,?_⟩
  · rw [mem_ball_zero_iff,h₁]
    exact mem_ball_zero_iff.mp hy.1
  · rw [radialMap,h₁,h₂,he,norm_direct]

/-- Polar integration over a truncated cone. -/
theorem sector_integral (hs : MeasurableSet s) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in sector s, F (direct x) * ENNReal.ofReal ((‖x‖^2)⁻¹)) =
    ∫⁻ v in s, F v ∂Billiard3D.area := by
  have h := Billiard3D.lintegral_polar (hF.indicator hs) 1
  rw [ENNReal.ofReal_one,one_mul,lintegral_indicator hs] at h
  refine Eq.trans ?_ h
  rw [← lintegral_indicator (sector_measurable hs),← lintegral_indicator measurableSet_ball]
  congr 1
  ext x
  by_cases hx : x ∈ Metric.ball (0 : E3) 1
  · rw [indicator_of_mem hx,← show direct x = ‖x‖⁻¹ • x from rfl]
    by_cases hy : direct x ∈ s
    · rw [indicator_of_mem (show x ∈ sector s from ⟨hx,hy⟩),indicator_of_mem hy]
    · rw [indicator_of_notMem (show x ∉ sector s from fun h => hy h.2),indicator_of_notMem hy,
        zero_mul]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ sector s from fun h => hx h.1)]

/-- Area change on a measurable part of the unit sphere.
F and G are representatives on the two ambient spaces. -/
theorem unit_change (hs : MeasurableSet s) (hu : ∀ v ∈ s, ‖v‖ = 1)
    (hv : ∀ v ∈ s, ‖g v‖ = 1) (hi : InjOn g s)
    (hd : ∀ v ∈ s, DifferentiableAt ℝ g v)
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ v ∈ s, F v = ENNReal.ofReal (area v (g v) (fderiv ℝ g v)) * G (g v)) :
    (∫⁻ v in s, F v ∂Billiard3D.area) = ∫⁻ v in g '' s, G v ∂Billiard3D.area := by
  have hc : ContinuousOn g s := fun v h => (hd v h).continuousAt.continuousWithinAt
  have hm := hs.image_of_continuousOn_injOn hc hi
  let A := fun x => expand (direct x) (g (direct x)) (fderiv ℝ g (direct x))
  have hA (x) (hx : x ∈ sector s) : HasFDerivWithinAt (radialMap g) (A x) (sector s) x :=
    (radial_deriv (sector_ne hu hx) (hd _ hx.2)).hasFDerivWithinAt
  rw [← sector_integral hs hF,← sector_integral hm hG,← radial_image hu hv,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (sector_measurable hs)
      hA (radial_inj hu hv hi)]
  refine setLIntegral_congr_fun (sector_measurable hs) fun x hx => ?_
  rw [he _ hx.2,radial_norm (hv _ hx.2),direct_radial (sector_ne hu hx) (hv _ hx.2),mul_assoc]
  rfl

/-- Normal coordinates on a target sphere. -/
def atWall (c : E3) (r : ℝ) (v : E3) := c + r • v
/-- Wall normal. -/
def wallNormal (c : E3) (r : ℝ) (q : E3) := r⁻¹ • (q-c)

/-- At wall normal. -/
theorem atWall_normal (hr : 0 < r) (q : E3) : atWall c r (wallNormal c r q) = q := by
  rw [atWall,wallNormal,smul_inv_smul₀ hr.ne',add_sub_cancel]

/-- Normal at wall. -/
theorem normal_atWall (hr : 0 < r) (v : E3) : wallNormal c r (atWall c r v) = v := by
  rw [atWall,wallNormal,add_sub_cancel_left,inv_smul_smul₀ hr.ne']

/-- Wall normal diff. -/
theorem wallNormal_diff (c : E3) (r : ℝ) (hd : DifferentiableAt ℝ g v) :
    HasFDerivAt (wallNormal c r ∘ g) (r⁻¹ • fderiv ℝ g v) v :=
  (hd.hasFDerivAt.sub_const c).const_smul r⁻¹

/-- Wall normal area. -/
theorem wallNormal_area (hr : 0 < r) (hu : ‖v‖ = 1) (hv : ‖wallNormal c r (g v)‖ = 1)
    (hd : DifferentiableAt ℝ g v) (ha : across v (wallNormal c r (g v)) (fderiv ℝ g v)) :
    area v (wallNormal c r (g v)) (fderiv ℝ (wallNormal c r ∘ g) v) * r^2 =
      area v (wallNormal c r (g v)) (fderiv ℝ g v) := by
  have h := area_mul hv hu ha (wallNormal c r (g v)) (r⁻¹ • (1:Op))
  rw [show r⁻¹ • (1:Op) * fderiv ℝ g v = r⁻¹ • fderiv ℝ g v from by ext1; rfl,
    area_scalar hv (inv_pos.mpr hr)] at h
  rw [(wallNormal_diff c r hd).fderiv,h]
  field_simp

/-- Wall integral. -/
theorem wall_integral (hr : 0 < r) (c : E3) (hs : MeasurableSet s)
    (hG : Measurable G) :
    (∫⁻ q in s, G q ∂Billiard3D.sphereArea c r) =
      ∫⁻ u in wallNormal c r '' s, ENNReal.ofReal (r^2) * G (atWall c r u) ∂Billiard3D.area := by
  have hm : MeasurableSet (wallNormal c r '' s) := hs.image_of_continuousOn_injOn
    (by unfold wallNormal; fun_prop) (Function.LeftInverse.injective (atWall_normal hr)).injOn
  rw [← lintegral_indicator hs,Billiard3D.lintegral_sphereArea (hG.indicator hs),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator hm]
  congr 1
  ext u
  by_cases hu : atWall c r u ∈ s
  · have hi : u ∈ wallNormal c r '' s := ⟨_,hu,normal_atWall hr u⟩
    rw [indicator_of_mem hi,← show atWall c r u = c + r • u from rfl,indicator_of_mem hu]
  have hi : u ∉ wallNormal c r '' s := by
    rintro ⟨q,hq,rfl⟩
    exact hu (by rw [atWall_normal hr]; exact hq)
  rw [indicator_of_notMem hi,← show atWall c r u = c + r • u from rfl,
    indicator_of_notMem hu,mul_zero]

/-- From unit directions to points on a target sphere.
The target uses ordinary area, including the radius squared. -/
theorem sphere_change (hr : 0 < r) (hs : MeasurableSet s) (hu : ∀ v ∈ s, ‖v‖ = 1)
    (hv : ∀ v ∈ s, ‖wallNormal c r (g v)‖ = 1) (hi : InjOn g s)
    (hd : ∀ v ∈ s, DifferentiableAt ℝ g v)
    (ha : ∀ v ∈ s, across v (wallNormal c r (g v)) (fderiv ℝ g v))
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ v ∈ s, F v = ENNReal.ofReal (area v (wallNormal c r (g v)) (fderiv ℝ g v)) * G (g v)) :
    (∫⁻ v in s, F v ∂Billiard3D.area) = ∫⁻ q in g '' s, G q ∂Billiard3D.sphereArea c r := by
  have hc : ContinuousOn g s := fun v h => (hd v h).continuousAt.continuousWithinAt
  rw [wall_integral hr c (hs.image_of_continuousOn_injOn hc hi) hG,image_image]
  have hi' : InjOn (wallNormal c r ∘ g) s :=
    fun _ hx _ hy h => hi hx hy (Function.LeftInverse.injective (atWall_normal hr (c := c)) h)
  have hG' : Measurable (fun u => ENNReal.ofReal (r^2) * G (atWall c r u)) :=
    measurable_const.mul (hG.comp (by unfold atWall; fun_prop))
  refine unit_change hs hu hv hi' (fun v h => (wallNormal_diff _ _ (hd v h)).differentiableAt)
    hF hG' ?_
  intro v h
  let D := area v (wallNormal c r (g v)) (fderiv ℝ (wallNormal c r ∘ g) v)
  change F v = ENNReal.ofReal D * (ENNReal.ofReal (r^2) * G (atWall c r (wallNormal c r (g v))))
  rw [he v h,atWall_normal hr,← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ D from abs_nonneg _)]
  unfold D
  rw [wallNormal_area hr (hu v h) (hv v h) (hd v h) (ha v h)]

end Flows.Billiards3D.Section.Curvature
