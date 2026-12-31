import Flows.Billiards3D.Endpoints.Ends

/-! # Smooth extension on an arbitrary prescribed list of lifted obstacles -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature

variable {T : Table} {z : Word T} {n k : ℕ} {i : ℤ} {x : E3 × E3}

/-- Arrivals for a finite list of balls.
The recurrence consumes the first flight. -/
def shot (a : Label T) (x : E3 × E3) :=
  (colPoint (T.ctr a.1 a.2) (T.radius a.1) x,colVel (T.ctr a.1 a.2) (T.radius a.1) x)

/-- Shoot. -/
def shoot (z : Word T) (i : ℤ) : ℕ → (E3 × E3) → E3 × E3
  | 0 => id
  | k+1 => shoot z (i+1) k ∘ shot (z (i+1))

/-- Target. -/
def target (z : Word T) (n : ℕ) (q v : E3) := (shoot z (-(n:ℤ)) (n+n) (q,v)).1

/-- Strict col. -/
theorem strict_col (hT : T.FiniteHorizon) (hx : x ∈ T.MPos)
    {a : Label T} (ha : T.F x ∈ T.onO a) : T.IsCol x a.1 a.2 (T.tau1 x) := by
  have h := strict_hit hT hx
  obtain ⟨j,u,hc⟩ := Table.isCol_tau1 h
  have hh : T.F x ∈ T.onO (j,u) := by
    rw [Table.F_eq h]
    exact hc.2.1
  rw [Table.onO_unique ha hh]
  exact hc

/-- Shot eq. -/
theorem shot_eq (hT : T.FiniteHorizon) (hx : x ∈ T.MPos)
    {a : Label T} (ha : T.F x ∈ T.onO a) : shot a x = T.F x := by
  have h := strict_col hT hx ha
  have hr := T.radius_pos a.1
  have hv : x.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.1]; exact one_ne_zero)
  rw [shot,← (Table.hit h).point_eq hr hv,← (Table.hit h).pout_eq hr hv,Table.F,Table.post_eq h]
  simp only [Hit.state,Table.hit_τ,sub_self,zero_smul,add_zero]

/-- Shot smooth. -/
theorem shot_smooth (hT : T.FiniteHorizon) (hx : x ∈ T.MPos)
    {a : Label T} (ha : T.F x ∈ T.onO a) : ContDiffAt ℝ 1 (shot a) x := by
  let c := T.ctr a.1 a.2
  let r := T.radius a.1
  have h := strict_col hT hx ha
  have hs : ⟪x.2,(Table.hit h).normal⟫ < 0 := by
    rw [Hit.normal,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (T.radius_pos _)) h.2.2
  obtain ⟨hD,hp⟩ := (Table.hit h).colDisc_pos (T.radius_pos _) hs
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

/-- A smooth extension giving the correct collision at every step. -/
theorem shoot_eq (hT : T.FiniteHorizon) (hx : x ∈ passage z i k) :
    shoot z i k x = T.F^[k] x ∧ ContDiffAt ℝ 1 (shoot z i k) x := by
  induction k generalizing i x with
  | zero => exact ⟨rfl,contDiffAt_id⟩
  | succ k ih =>
    rw [passage,mem_ofPred_eq] at hx
    have ht := (passage_start hx.2.2.2).2
    have he := shot_eq hT hx.1 ht
    obtain ⟨h₁,h₂⟩ := ih hx.2.2.2
    rw [shoot]
    refine ⟨by rw [Function.comp_apply,he,h₁,Function.iterate_succ_apply],?_⟩
    exact ContDiffAt.comp _ (by rw [he]; exact h₂) (shot_smooth hT hx.1 ht)

/-- Target smooth. -/
theorem target_smooth (hT : T.FiniteHorizon) {q v : E3}
    (hx : (q,v) ∈ passage z (-(n:ℤ)) (n+n)) : ContDiffAt ℝ 1 (target z n q) v := by
  have hh : ContDiffAt ℝ 1 (fun v => (q,v)) v :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((shoot_eq hT hx).2.comp v (f := fun v => (q,v)) hh).fst

/-- Target ends. -/
theorem target_ends (hT : T.FiniteHorizon) {q v : E3}
    (hx : (q,v) ∈ passage z (-(n:ℤ)) (n+n)) :
    ends T n (q,v) = (q,target z n q v) := by
  rw [ends,target,(shoot_eq hT hx).1]

/-- Target wall. -/
theorem target_wall (hT : T.FiniteHorizon) {q v : E3}
    (hx : (q,v) ∈ passage z (-(n:ℤ)) (n+n)) :
    ‖wallNormal (T.ctr (z n).1 (z n).2) (T.radius (z n).1) (target z n q v)‖ = 1 := by
  have h := (record_segment hT hx).sphere _ (inside_right n)
  rw [record_end] at h
  rw [wallNormal,target,(shoot_eq hT hx).1,norm_smul,h,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (T.radius_pos _)),inv_mul_cancel₀ (T.radius_pos _).ne']

/-- Null sets of directions have null terminal area.
The two ambient extensions are used only on the prescribed Borel set.
No nonvanishing determinant assumption is needed for this direction. -/
theorem sphere_null {s : Set E3} {g : E3 → E3} {c : E3} {r : ℝ}
    (hr : 0 < r) (hs : MeasurableSet s) (hu : ∀ v ∈ s, ‖v‖ = 1)
    (hv : ∀ v ∈ s, ‖wallNormal c r (g v)‖ = 1) (hi : InjOn g s)
    (hd : ∀ v ∈ s, ContDiffAt ℝ 1 g v) (h₀ : Billiard3D.area s = 0) :
    sphereArea c r (g '' s) = 0 := by
  classical
  let G := wallNormal c r ∘ g
  let D (v : E3) := Curvature.area v (G v) (fderiv ℝ G v)
  have hG (v) (h : v ∈ s) : ContDiffAt ℝ 1 G v :=
    (contDiffAt_const (c := r⁻¹)).smul ((hd v h).sub (contDiffAt_const (c := c)))
  have hD : ContinuousOn D s := by
    intro v h
    have hh := hG v h
    exact (area_continuous hh.continuousAt (hh.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hm : Measurable (s.indicator D) := by
    convert hD.measurable_piecewise (g := fun _ => 0) continuousOn_const hs using 1
    ext1 x
    by_cases hx : x ∈ s <;> simp [hx]
  have hi' : InjOn G s :=
    fun _ hx _ hy h => hi hx hy (Function.LeftInverse.injective (atWall_normal hr (c := c)) h)
  have ht := unit_change hs hu hv hi' (fun v h =>
    (hG v h).differentiableAt one_ne_zero) hm.ennreal_ofReal
      (G := fun _ => 1) measurable_const (by
        intro v h
        simp only [indicator_of_mem h,mul_one]
        rfl)
  rw [Measure.restrict_eq_zero.mpr h₀,lintegral_zero_measure] at ht
  have hc : ContinuousOn g s := fun _ h => (hd _ h).continuousAt.continuousWithinAt
  have h' := wall_integral hr c (hs.image_of_continuousOn_injOn hc hi)
    (G := fun _ => 1) measurable_const
  rw [image_image,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h'
  change _ = _ * ∫⁻ _ in G '' s, (1 : ℝ≥0∞) ∂Billiard3D.area at h'
  change (0 : ℝ≥0∞) = ∫⁻ _ in G '' s, (1 : ℝ≥0∞) ∂Billiard3D.area at ht
  rw [← ht,mul_zero] at h'
  simpa using h'

/-- Target null. -/
theorem target_null (hT : T.FiniteHorizon) (hn : 0 < n)
    {q : E3} {s : Set E3} (hs : MeasurableSet s)
    (h : ∀ v ∈ s, (q,v) ∈ passage z (-(n:ℤ)) (n+n))
    (h₀ : Billiard3D.area s = 0) :
    sphereArea (T.ctr (z n).1 (z n).2) (T.radius (z n).1) (target z n q '' s) = 0 := by
  refine sphere_null (T.radius_pos _) hs (fun _ hv => (passage_start (h _ hv)).1.1)
    (fun _ hv => target_wall hT (h _ hv)) ?_ (fun _ hv => target_smooth hT (h _ hv)) h₀
  intro v hv u hu he
  have h' := ends_injective hT z hn (h _ hv) (h _ hu) (by
    rw [target_ends hT (h _ hv),target_ends hT (h _ hu),he])
  exact (Prod.mk.inj h').2
end Flows.Billiards3D.Section.Polygon
