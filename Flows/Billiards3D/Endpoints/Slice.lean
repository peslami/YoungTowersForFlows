import Flows.Billiards3D.Endpoints.Cone

/-! # Change of area with the initial position fixed -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {n : ℕ} {s : Set E3}

/-- A fixed initial position and lifted itinerary.
Every collision through the target, including the initial one,
uses the prescribed lifted ball. -/
structure Follows (z : Orbit T) (i : ℤ) (n : ℕ) (w : Orbit T) : Prop where
  start : z.q i = w.q i
  same : ∀ j ∈ Icc i (i+n+1), z.ball j = w.ball j

/-- Slice. -/
def slice (z : Orbit T) (i : ℤ) (n : ℕ) := {v | ∃ w, Follows z i n w ∧ w.v i = v}

/-- Map eq. -/
theorem Follows.map_eq (h : Follows z i n w) :
    Curvature.terminal z i n = Curvature.terminal w i n :=
  terminal_same z i w n h.start (fun _ hj => h.same _ ⟨hj.1.le,hj.2⟩)

/-- Target. -/
theorem Follows.target (h : Follows z i n w) :
    wallNormal (center z (i+n+1)) (z.radius (i+n+1))
      (terminal z i n (w.v i)) = w.normal (i+n+1) := by
  rw [h.map_eq,terminal_eq,wallNormal,center,Orbit.radius,h.same _ ⟨by omega,le_rfl⟩]
  rfl

/-- Same pair. -/
theorem Follows.same_pair (h : Follows z i n w) (k : Follows z i n u) :
    ∀ j ∈ Icc i (i+n+1), w.ball j = u.ball j :=
  fun j hj => (h.same j hj).symm.trans (k.same j hj)

/-- Agree. -/
theorem Follows.agree (h : Follows z i n w) (k : Follows z i n u) :
    Agree w u (Icc i (i+n+1)) := by
  refine agree_iff.mpr ⟨0,fun j hj => ?_⟩
  rw [h.same_pair k j hj,add_zero]
  exact ⟨rfl,rfl⟩

/-- The terminal position determines the initial direction. -/
theorem terminal_injective (z : Orbit T) (i : ℤ) (n : ℕ) :
    InjOn (terminal z i n) (slice z i n) := by
  rintro _ ⟨w,h,rfl⟩ _ ⟨u,k,rfl⟩ he
  have ht : i < i+n+1 := by omega
  have he' : w.q (i+n+1) = u.q (i+n+1) := by
    exact ((terminal_eq w i n).symm.trans (congrFun h.map_eq.symm _)).trans
      (he.trans ((congrFun k.map_eq _).trans (terminal_eq u i n)))
  have h₁ : dq w u i = 0 := by
    rw [dq,Orbit.radial,Orbit.radial,h.same_pair k _ (left_mem_Icc.mpr ht.le),
      ← h.start,← k.start,sub_self]
  have h₂ : dq w u (i+n+1) = 0 := by
    rw [dq,Orbit.radial,Orbit.radial,h.same_pair k _ (right_mem_Icc.mpr ht.le),he',sub_self]
  obtain ⟨_,hp⟩ := (h.agree k).endpoints ht h₁ h₂
  exact (congrArg Prod.snd (hp _ (left_mem_Icc.mpr ht.le))).symm

/-- Terminal jac. -/
def terminalJac (z : Orbit T) (i : ℤ) (n : ℕ) (v : E3) :=
  area v (wallNormal (center z (i+n+1)) (z.radius (i+n+1)) (terminal z i n v))
    (fderiv ℝ (terminal z i n) v)

/-- Jac. -/
theorem Follows.jac (h : Follows z i n w) :
    terminalJac z i n (w.v i) = Curvature.jac w i n / w.cosine (i+n+1) := by
  rw [terminalJac,h.target,h.map_eq,terminal_area]

section

variable {T : Table} (z : Orbit T) (i : ℤ) (n : ℕ)

/-- Smoothness on the incoming branch.
The root calculation follows Billiard3D.Steps.ImageStep, contDiffAt_colTime. -/
theorem arrival_smooth : ContDiffAt ℝ 1 (arrival z i) (z.col i) := by
  let c := center z (i+1)
  let r := z.radius (i+1)
  let x := z.col i
  obtain ⟨hD,hp⟩ := (contact z i).colDisc_pos (z.radius_pos _) (contact_strict z i)
  have h₁ : ContDiffAt ℝ 1 (fun y : E3 × E3 => y.1-c) x := contDiffAt_fst.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ 1 (fun y : E3 × E3 => y.2) x := contDiffAt_snd
  have h₃ : ContDiffAt ℝ 1 (colDisc c r) x :=
    ((h₁.inner ℝ h₂).pow 2).sub ((h₂.norm_sq ℝ).mul ((h₁.norm_sq ℝ).sub contDiffAt_const))
  have h₄ : ContDiffAt ℝ 1 (colTime c r) x :=
    ((h₁.inner ℝ h₂).neg.sub (h₃.sqrt hD.ne')).div (h₂.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  have hq : ContDiffAt ℝ 1 (colPoint c r) x := contDiffAt_fst.add (h₄.smul h₂)
  have hn : ContDiffAt ℝ 1 (colNormal c r) x :=
    (contDiffAt_const (c := r⁻¹)).smul (hq.sub (contDiffAt_const (c := c)))
  have hv : ContDiffAt ℝ 1 (colVel c r) x :=
    h₂.sub ((contDiffAt_const.mul (h₂.inner ℝ hn)).smul hn)
  exact hq.prodMk hv

/-- Route smooth. -/
theorem route_smooth : ContDiffAt ℝ 1 (route z i n) (z.col i) := by
  induction n with
  | zero => exact contDiffAt_id
  | succ n ih =>
    rw [route]
    exact ContDiffAt.comp _ (by rw [route_col]; exact arrival_smooth _ _) ih

/-- Terminal smooth. -/
theorem terminal_smooth : ContDiffAt ℝ 1 (terminal z i n) (z.v i) := by
  have h : ContDiffAt ℝ 1 (fun v => (z.q i,v)) (z.v i) :=
    contDiffAt_const.prodMk contDiffAt_id
  have h' := (route_smooth z i (n+1)).comp (z.v i) (f := fun v => (z.q i,v)) h
  exact h'.fst

/-- Area continuous. -/
theorem area_continuous {U : E3 → E3} {A : E3 → Op} {x : E3}
    (hu : ContinuousAt U x) (ha : ContinuousAt A x) :
    ContinuousAt (fun v => area v (U v) (A v)) x := by
  have h (V : E3 → E3) (hv : ContinuousAt V x) :
      ContinuousAt (fun v => (innerSL ℝ v).smulRight (V v)) x := by
    exact (((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp
      (innerSL ℝ (E := E3)).continuous).continuousAt).clm_apply hv
  have h' : ContinuousAt (fun v => expand v (U v) (A v)) x :=
    (ha.mul (continuousAt_const.sub (h id continuousAt_id))).add (h U hu)
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp h').abs

/-- Terminal jac continuous. -/
theorem terminalJac_continuous : ContinuousAt (terminalJac z i n) (z.v i) :=
  area_continuous (wallNormal_diff _ _ (terminal_diff _ _ _).differentiableAt).continuousAt
    ((terminal_smooth _ _ _).continuousAt_fderiv one_ne_zero)

end

/-- Jac eq. -/
theorem Follows.jac_eq (h : Follows z i n w) : terminalJac z i n = terminalJac w i n := by
  funext v
  rw [terminalJac,terminalJac,h.map_eq,center,Orbit.radius,h.same _ ⟨by omega,le_rfl⟩]
  rfl

/-- Jac pos. -/
theorem Follows.jac_pos (h : Follows z i n w) : 0 < terminalJac z i n (w.v i) := by
  rw [h.jac]
  exact div_pos (Curvature.jac_pos w i n) (w.cosine_pos _)

/-- Terminal slice. -/
theorem terminal_slice (h : s ⊆ slice z i n) :
    ∀ v ∈ s, DifferentiableAt ℝ (terminal z i n) v := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := h hv
  rw [hw.map_eq]
  exact (terminal_diff _ _ _).differentiableAt

/-- Terminal jac slice. -/
theorem terminalJac_slice (h : s ⊆ slice z i n) : ContinuousOn (terminalJac z i n) s := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := h hv
  rw [hw.jac_eq]
  exact (terminalJac_continuous w i n).continuousWithinAt

/-- Slice change. -/
theorem slice_change (hs : MeasurableSet s) (h : s ⊆ slice z i n)
    {F G : E3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ v ∈ s, F v = ENNReal.ofReal (terminalJac z i n v) * G (terminal z i n v)) :
    (∫⁻ v in s, F v ∂Billiard3D.area) =
    ∫⁻ q in terminal z i n '' s, G q ∂sphereArea (center z (i+n+1)) (z.radius (i+n+1)) := by
  refine sphere_change (z.radius_pos _) hs ?_ ?_ ((terminal_injective _ _ _).mono h)
    (terminal_slice h) ?_ hF hG he
  · intro v hv
    obtain ⟨w,_,rfl⟩ := h hv
    exact w.v_unit i
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := h hv
    rw [hw.target]
    exact w.normal_unit _
  intro v hv
  obtain ⟨w,hw,rfl⟩ := h hv
  rw [hw.target,hw.map_eq]
  exact terminal_across _ _ _

/-- Area change on any measurable subset of a fixed itinerary.
The initial position is fixed. The Jacobian is evaluated by Follows.jac. -/
theorem slice_integral (hs : MeasurableSet s) (h : s ⊆ slice z i n)
    {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v in s, ENNReal.ofReal (terminalJac z i n v) * G (terminal z i n v) ∂Billiard3D.area) =
    ∫⁻ q in terminal z i n '' s, G q ∂sphereArea (center z (i+n+1)) (z.radius (i+n+1)) := by
  classical
  have h₁ : ContinuousOn (terminal z i n) s :=
    fun v hv => (terminal_slice h v hv).continuousAt.continuousWithinAt
  have h₂ := h₁.measurable_piecewise (g := fun _ => 0) continuousOn_const hs
  have h₃ := (terminalJac_slice h).measurable_piecewise (g := fun _ => 0) continuousOn_const hs
  have h₄ := h₃.ennreal_ofReal.mul (hG.comp h₂)
  have he := slice_change hs h h₄ hG (fun v hv => by simp [hv])
  refine Eq.trans (setLIntegral_congr_fun hs ?_) he
  intro v hv
  simp [hv]

/-- Slice inverse. -/
theorem slice_inverse (hs : MeasurableSet s) (h : s ⊆ slice z i n) :
    ∃ V : E3 → E3, Measurable V ∧ ∀ v ∈ s, V (terminal z i n v) = v := by
  have hc : ContinuousOn (terminal z i n) s :=
    fun v hv => (terminal_slice h v hv).continuousAt.continuousWithinAt
  have he := hc.measurableEmbedding hs ((terminal_injective _ _ _).mono h)
  obtain ⟨V,hV,h'⟩ := he.exists_measurable_extend
    (g := (Subtype.val : s → E3)) measurable_subtype_coe (fun _ => inferInstance)
  exact ⟨V,hV,fun v hv => congrFun h' ⟨v,hv⟩⟩

/-- Density. -/
theorem Follows.density (h : Follows z i n w) :
    ⟪w.v i,z.normal i⟫ / terminalJac z i n (w.v i) =
      w.cosine i * w.cosine (i+n+1) / Curvature.jac w i n := by
  have hn : z.normal i = w.normal i := by
    rw [Orbit.normal,Orbit.normal,Orbit.radial,Orbit.radial,Orbit.radius,Orbit.radius,h.start,
      h.same i ⟨le_rfl,by omega⟩]
  rw [h.jac,hn,← Orbit.cosine,div_div_eq_mul_div]

/-- Slice pos. -/
theorem slice_pos (h : s ⊆ slice z i n) (v : E3) (hv : v ∈ s) :
    0 < terminalJac z i n v := by
  obtain ⟨w,hw,rfl⟩ := h hv
  exact hw.jac_pos

/-- Flux density at fixed initial position.
The inverse V is measurable on the ambient space and is only used on
the terminal image. The density on this image is given by Follows.density. -/
theorem slice_flux (hs : MeasurableSet s) (h : s ⊆ slice z i n)
    {V : E3 → E3} (hV : Measurable V) (hi : ∀ v ∈ s, V (terminal z i n v) = v)
    {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v in s, ENNReal.ofReal ⟪v,z.normal i⟫ * F v ∂Billiard3D.area) =
    ∫⁻ q in terminal z i n '' s,
      ENNReal.ofReal (⟪V q,z.normal i⟫ / terminalJac z i n (V q)) * F (V q)
        ∂sphereArea (center z (i+n+1)) (z.radius (i+n+1)) := by
  classical
  let J₀ := s.piecewise (terminalJac z i n) (fun _ => 0)
  have hJ : Measurable J₀ := (terminalJac_slice h).measurable_piecewise continuousOn_const hs
  let G := fun q => ENNReal.ofReal (⟪V q,z.normal i⟫ / J₀ (V q)) * F (V q)
  have hG : Measurable G :=
    ((hV.inner measurable_const).div (hJ.comp hV)).ennreal_ofReal.mul (hF.comp hV)
  have h₁ := slice_integral hs h hG
  have ht := (show ContinuousOn (terminal z i n) s from
    fun v hv => (terminal_slice h v hv).continuousAt.continuousWithinAt)
  have hm := hs.image_of_continuousOn_injOn ht ((terminal_injective _ _ _).mono h)
  refine Eq.trans (setLIntegral_congr_fun hs ?_) (h₁.trans (setLIntegral_congr_fun hm ?_))
  · intro v hv
    simp only [G,J₀,hi v hv,Set.piecewise,ite_eq_left hv]
    rw [← mul_assoc,
      ← ENNReal.ofReal_mul (slice_pos h v hv).le,mul_div_cancel₀ _ (slice_pos h v hv).ne']
  rintro _ ⟨v,hv,rfl⟩
  simp [G,J₀,hi v hv,hv]

/-- The inverse cosine bound over a single itinerary. -/
theorem slice_bound (hs : MeasurableSet s) (h : s ⊆ slice z i n) (d : Control T)
    {P : E3 → ℝ} (hp : ∀ w, Follows z i n w → w.v i ∈ s →
      P (w.v i) = ∏ j ∈ Finset.range (n+1), (w.cosine (i+j+1))⁻¹) :
    (∫⁻ v in s, ENNReal.ofReal (gain d ^ (n+1) * P v) ∂Billiard3D.area) ≤
      sphereArea (center z (i+n+1)) (z.radius (i+n+1)) univ := by
  have h₀ := slice_integral hs h (G := fun _ => 1) measurable_const
  simp only [mul_one,setLIntegral_one] at h₀
  refine le_trans ?_ (le_trans h₀.le (measure_mono (subset_univ _)))
  refine setLIntegral_mono' hs ?_
  intro v hv
  obtain ⟨w,hw,rfl⟩ := h hv
  rw [hp w hw hv,hw.jac]
  exact ENNReal.ofReal_le_ofReal (jac_gain w i d n)

end Flows.Billiards3D.Section.Curvature
