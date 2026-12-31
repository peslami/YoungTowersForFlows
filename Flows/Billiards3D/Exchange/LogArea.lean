import Flows.Billiards3D.Endpoints.Gain

/-! # Compare logarithmic area changes by mapping a unit ball -/

open Set Billiard3D Real MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {X Y : Op} {v : E3} {a b s t C : ℝ}

/-- Det ball. -/
theorem det_ball (F : E3 →ₗ[ℝ] E3) (hc : 0 < C) (h : ∀ x, ‖F x‖ ≤ C * ‖x‖) :
    |LinearMap.det F| ≤ C^3 := by
  have hs : F '' ball 0 1 ⊆ ball 0 C := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    exact (h x).trans_lt (mul_lt_of_lt_one_right hc hx)
  have hm := measure_mono (μ := volume) hs
  rw [Measure.addHaar_image_linearMap,Measure.addHaar_ball_of_pos volume _ hc,
    finrank_euclideanSpace_fin,ENNReal.mul_le_mul_iff_left
      (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hc.le _)).mp hm

/-- Det ratio. -/
theorem det_ratio (hy : 0 < |LinearMap.det Y.toLinearMap|) (hc : 0 < C)
    (h : ∀ x, ‖X x‖ ≤ C * ‖Y x‖) :
    |LinearMap.det X.toLinearMap| ≤ C^3 * |LinearMap.det Y.toLinearMap| := by
  let B := Y.toLinearMap.equivOfDetNeZero (abs_pos.mp hy)
  let F := X.toLinearMap.comp (B.symm : E3 →ₗ[ℝ] E3)
  have hf (x) : ‖F x‖ ≤ C * ‖x‖ := by
    have he : Y (B.symm x) = x := B.apply_symm_apply x
    change ‖X (B.symm x)‖ ≤ _
    simpa only [he] using h (B.symm x)
  have he : X.toLinearMap = F * Y.toLinearMap := by
    ext1 x
    exact congrArg X (B.symm_apply_apply x).symm
  rw [he,map_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (det_ball F hc hf) hy.le

/-- Log det one. -/
theorem log_det_one (hx : 0 < |LinearMap.det X.toLinearMap|)
    (hy : 0 < |LinearMap.det Y.toLinearMap|) (hc : 0 ≤ C)
    (h : ∀ x, ‖X x‖ ≤ (1+C) * ‖Y x‖) :
    log |LinearMap.det X.toLinearMap| - log |LinearMap.det Y.toLinearMap| ≤ 3*C := by
  have hs : 0 < 1+C := by positivity
  have ht := Real.log_le_log hx (det_ratio hy hs h)
  rw [Real.log_mul (pow_pos hs _).ne' hy.ne',Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht,Real.log_le_sub_one_of_pos hs]

/-- Logarithmic determinant comparison by a relative error.
Only the lower bounds of the two operators are needed. -/
theorem log_det (hx : 0 < |LinearMap.det X.toLinearMap|)
    (hy : 0 < |LinearMap.det Y.toLinearMap|) (hc : 0 ≤ C)
    (h : ∀ x, ‖X x-Y x‖ ≤ C * ‖Y x‖)
    (h' : ∀ x, ‖X x-Y x‖ ≤ C * ‖X x‖) :
    |log |LinearMap.det X.toLinearMap| - log (|LinearMap.det Y.toLinearMap|)| ≤ 3*C := by
  have hh (x) : ‖X x‖ ≤ (1+C)*‖Y x‖ := by
    linarith only [h x,norm_sub_norm_le (X x) (Y x)]
  have hh' (x) : ‖Y x‖ ≤ (1+C)*‖X x‖ := by
    have ht := norm_sub_norm_le (Y x) (X x)
    rw [norm_sub_rev] at ht
    linarith only [h' x,ht]
  exact abs_le.mpr ⟨by linarith only [log_det_one hy hx hc hh'],log_det_one hx hy hc hh⟩

/-- Log det lipschitz. -/
theorem log_det_lipschitz (hx : 0 < |LinearMap.det X.toLinearMap|)
    (hy : 0 < |LinearMap.det Y.toLinearMap|) (ha : 0 < a)
    (h : ∀ x, a * ‖x‖^2 ≤ ⟪x,X x⟫) (h' : ∀ x, a * ‖x‖^2 ≤ ⟪x,Y x⟫) :
    |log |LinearMap.det X.toLinearMap| - log (|LinearMap.det Y.toLinearMap|)| ≤
      3 * (‖X-Y‖ * a⁻¹) := by
  have hf {Z : Op} (hz : ∀ x, a * ‖x‖^2 ≤ ⟪x,Z x⟫) (x : E3) :
      ‖X x-Y x‖ ≤ ‖X-Y‖ * a⁻¹ * ‖Z x‖ := by
    rw [mul_assoc]
    apply ((X-Y).le_opNorm x).trans
    refine mul_le_mul_of_nonneg_left (extract_norm ha (norm_nonneg _) (norm_nonneg _) ?_)
      (norm_nonneg _)
    rw [mul_comm ‖Z x‖]
    exact (hz x).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  exact log_det hx hy (by positivity) (hf h') (hf h)

/-- Plane norm. -/
theorem plane_norm (hv : ‖v‖ = 1) : ‖plane v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact transverse.norm_le x hv

/-- Projected pos. -/
theorem projected_pos (hv : ‖v‖ = 1) (h : Form X) (ha : Axis X v) (x : E3) :
    0 ≤ ⟪x,(X * plane v) x⟫ := by
  have he := h.pos (transverse v x)
  have hg := ha.perp h (plane_range hv x)
  rw [show ⟪transverse v x,X (transverse v x)⟫ =
      ⟪x,X (transverse v x)⟫ - ⟪v,x⟫ * ⟪v,X (transverse v x)⟫
    from by rw [← real_inner_smul_left,← inner_sub_left]; rfl,hg,mul_zero,sub_zero] at he
  exact he

/-- Flight expand. -/
theorem flight_expand (v : E3) (s : ℝ) (X : Op) :
    expand v v (1+s • X) = 1 + s • (X * plane v) := by
  ext1 x
  change transverse v x + s • X (transverse v x) + ⟪v,x⟫ • v = x + s • X (transverse v x)
  rw [add_right_comm,transverse,sub_add_cancel]

/-- Relative flight. -/
theorem relative_flight (hY : ∀ x, 0 ≤ ⟪x,Y x⟫) (hs : 0 < s) (ht : 0 < t) (x : E3) :
    ‖(1+s • X : Op) x - (1+t • Y : Op) x‖ ≤
      (s*‖X-Y‖ + |s-t| * t⁻¹) * ‖(1+t • Y : Op) x‖ := by
  have hx : ‖x‖ ≤ ‖x+t • Y x‖ := by
    rw [← one_mul ‖x+t • Y x‖,← inv_one]
    refine extract_norm one_pos (norm_nonneg _) (norm_nonneg _) ?_
    have hi := (le_abs_self _).trans (abs_real_inner_le_norm (x+t • Y x) x)
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm] at hi
    linarith only [hi,mul_nonneg ht.le (hY x)]
  have hy : ‖Y x‖ ≤ t⁻¹ * ‖x+t • Y x‖ := by
    refine extract_norm ht (norm_nonneg _) (norm_nonneg _) ?_
    have hi := (le_abs_self _).trans (abs_real_inner_le_norm (x+t • Y x) (Y x))
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hi
    linarith only [hi,hY x]
  change ‖x+s • X x-(x+t • Y x)‖ ≤ _ * ‖x+t • Y x‖
  rw [show x+s • X x-(x+t • Y x) = s • (X x-Y x) + (s-t) • Y x by module,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (((X-Y).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) hs.le)
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

/-- Relative bound. -/
theorem relative_bound (hY : ∀ x, 0 ≤ ⟪x,Y x⟫) (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ C) (ht' : t⁻¹ ≤ C) (x : E3) :
    ‖(1+s • X : Op) x - (1+t • Y : Op) x‖ ≤
      C * (‖X-Y‖ + |s-t|) * ‖(1+t • Y : Op) x‖ := by
  refine (relative_flight hY hs ht x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_add,mul_comm |s-t|]
  exact add_le_add (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))

variable {T : Table} {d : Control T} {R : ℝ} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- The projected curvature of a point source.
The projection removes the ambient component along the velocity. -/
def projected (w : Orbit T) (i : ℤ) (n : ℕ) := out w i n * plane (w.v i)

/-- Projected nonneg. -/
theorem projected_nonneg (w : Orbit T) (i : ℤ) (n : ℕ) (x : E3) :
    0 ≤ ⟪x,projected w i n x⟫ :=
  projected_pos (w.v_unit _) (out_form w i n) (out_axis w i n) x

/-- Stretch det. -/
theorem stretch_det (w : Orbit T) (i : ℤ) (n : ℕ) :
    stretch w i n = |LinearMap.det (1+w.length i • projected w i n : Op).toLinearMap| := by
  rw [stretch,area,flight_expand]
  rfl

/-- Stretch pos. -/
theorem stretch_pos (w : Orbit T) (i : ℤ) (n : ℕ) : 0 < stretch w i n :=
  zero_lt_one.trans_le (stretch_bound w i n).2.1

/-- Logarithmic determinant during one flight.
The length error has a uniform coefficient independent of incidence. -/
theorem log_stretch (h : Bounds d R) (w u : Orbit T) (i : ℤ) (n m : ℕ) :
    |log (stretch u i m) - log (stretch w i n)| ≤
      3 * (R * (‖projected u i m - projected w i n‖ + |w.length i-u.length i|)) := by
  have hp := zero_lt_one.trans_le h.one
  have hu := stretch_pos u i m
  have hw := stretch_pos w i n
  rw [stretch_det] at hu hw
  rw [stretch_det,stretch_det]
  refine log_det hu hw (by positivity) (fun x => ?_) (fun x => ?_)
  · rw [abs_sub_comm]
    exact relative_bound (projected_nonneg w i n) (u.length_pos i) (w.length_pos i)
      ((d.upper u i).trans h.flight) ((inv_anti₀ d.gap.1 (d.lower w i)).trans h.short) x
  rw [norm_sub_rev,norm_sub_rev (projected u i m)]
  exact relative_bound (projected_nonneg u i m) (w.length_pos i) (u.length_pos i)
    ((d.upper w i).trans h.flight) ((inv_anti₀ d.gap.1 (d.lower u i)).trans h.short) x
end Flows.Billiards3D.Section.Curvature
