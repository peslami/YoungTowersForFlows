import Flows.Billiards3D.Exchange.Polygon
import Flows.Billiards3D.Rotation.Rotation

/-! # Comparing a stationary polygon with one regular trajectory -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i l r : ℤ}

/-- Differences relative to the given regular trajectory. -/
def a (w : Orbit T) (x : Positions) (i : ℤ) := x i - w.q i
/-- Difference of outgoing velocities. -/
def b (w : Orbit T) (x : Positions) (i : ℤ) := velocity x i - w.v i
/-- Scalar. -/
def scalar (w : Orbit T) (x : Positions) (i : ℤ) := -⟪a w x i,b w x i⟫

/-- Comparison along a segment of a regular word.
Only the reference trajectory must have a positive incidence.
The last vertex may include a jump onto the next flight. -/
structure Part (w : Orbit T) (x : Positions) (l r : ℤ) : Prop where
  near : ∀ i ∈ Icc l r, x i ∈ zone T (w.ball i)
  support : ∀ i ∈ Ioc l r, 0 ≤ ⟪jump x i,a w x i⟫

/-- Mono. -/
theorem Part.mono {l' r' : ℤ} (h : Part w x l r) (hl : l ≤ l') (hr : r' ≤ r) :
    Part w x l' r' :=
  ⟨fun i hi => h.near i (Icc_subset_Icc hl hr hi),
   fun i hi => h.support i (Ioc_subset_Ioc hl hr hi)⟩

/-- Distinct. -/
theorem distinct (w : Orbit T) (i : ℤ) : w.ball i ≠ w.ball (i+1) := by
  intro he
  have ht := Curvature.center_direction w i
  unfold Curvature.centers at ht
  rw [he,sub_self,inner_zero_right] at ht
  exact lt_irrefl _ ht

/-- Leg. -/
theorem leg {δ : ℝ} (hd : T.SepBound δ) (hi : x i ∈ zone T (w.ball i))
    (hj : x (i+1) ∈ zone T (w.ball (i+1))) : δ ≤ length x i := by
  let y : Positions := fun k => if k = i ∨ k = i+1 then x k else T.ctr (w.ball k).1 (w.ball k).2
  have hy : y ∈ sites T w.ball := by
    intro k
    unfold y
    split
    · next hk =>
        rcases hk with rfl|rfl
        · exact hi
        exact hj
    exact Metric.mem_closedBall_self (T.radius_pos _).le
  simpa only [length,y,or_true,true_or,ite_true] using separation hd hy (distinct w i)

/-- Leg pos. -/
theorem Part.leg_pos (h : Part w x l r) (hi : i ∈ Ico l r) : 0 < length x i := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  exact hd.1.trans_le (leg hd (h.near i ⟨hi.1,hi.2.le⟩)
    (h.near (i+1) (by rw [mem_Icc]; rw [mem_Ico] at hi; omega)))

/-- A bound. -/
theorem a_bound (hi : x i ∈ zone T (w.ball i)) : ‖a w x i‖ ≤ 2*w.radius i := by
  have ht := Metric.mem_closedBall.mp hi
  rw [dist_eq_norm] at ht
  unfold a
  rw [← sub_sub_sub_cancel_right (x i) (w.q i) (T.ctr (w.ball i).1 (w.ball i).2)]
  exact (norm_sub_le _ _).trans ((add_le_add ht (w.radial_norm i).le).trans_eq (two_mul _).symm)

/-- B bound. -/
theorem b_bound (w : Orbit T) (x : Positions) (i : ℤ) : ‖b w x i‖ ≤ 2 := by
  have hv : ‖velocity x i‖ ≤ 1 := by
    rcases (norm_nonneg (x (i+1)-x i)).eq_or_lt with he|he
    · simp [velocity,unit,he.symm]
    exact (velocity_unit (x := x) (i := i) he).le
  exact (norm_sub_le _ _).trans (by rw [w.v_unit]; linarith only [hv])

/-- The supporting plane of the reference sphere. -/
theorem normal_bound (hi : x i ∈ zone T (w.ball i)) :
    ‖a w x i‖^2 ≤ -2*w.radius i * ⟪a w x i,w.normal i⟫ := by
  have ht := Metric.mem_closedBall.mp hi
  rw [dist_eq_norm] at ht
  have hu : ‖a w x i + w.radial i‖ ≤ w.radius i := by
    unfold a Orbit.radial
    rw [sub_add_sub_cancel]
    exact ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_add_sq_real,w.radial_norm] at hs
  rw [Orbit.normal,real_inner_smul_right]
  have hp := w.radius_pos i
  field_simp
  linarith only [hs]

end Flows.Billiards3D.Section.Polygon
end

/- The scalar decrease needs only one regular trajectory. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i l r : ℤ}

/-- Loss along a flight, up to the next reflection. -/
theorem loss_flight (w : Orbit T) (hl : 0 < length x i) :
    scalar w x i + ⟪a w x (i+1),b w x i⟫ =
      (w.length i + length x i)/2 * ‖b w x i‖^2 := by
  have he : a w x (i+1) - a w x i =
      length x i • velocity x i - w.length i • w.v i := by
    unfold a
    rw [flight hl,w.flight]
    abel
  rw [scalar,neg_add_eq_sub,← inner_sub_left,he,b,weighted_difference
    ((velocity_unit hl).trans (w.v_unit i).symm),add_comm (length x i)]

/-- Loss jump. -/
theorem loss_jump (h : Part w x l r) (hi : i ∈ Ico l r) :
    w.cosine (i+1)/w.radius (i+1)*‖a w x (i+1)‖^2 ≤
      ⟪a w x (i+1),b w x (i+1)-b w x i⟫ := by
  rw [mem_Ico] at hi
  have hp := h.support (i+1) (by rw [mem_Ioc]; omega)
  rw [real_inner_comm] at hp
  have he : b w x (i+1)-b w x i =
      jump x (i+1) - (2*w.cosine (i+1)) • w.normal (i+1) := by
    unfold b jump
    rw [w.reflection,add_sub_cancel_right]
    abel
  rw [he,inner_sub_right,real_inner_smul_right]
  have hn := normal_bound (x := x) (h.near (i+1) (by rw [mem_Icc]; omega))
  have hc := w.cosine_pos (i+1)
  have hr := w.radius_pos (i+1)
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left hn hc.le,mul_nonneg hp hr.le]

/-- Scalar loss on a stationary segment.
No lower incidence bound is imposed on the minimizing vertex. -/
theorem Part.loss (h : Part w x l r) (hi : i ∈ Ico l r) :
    (w.length i + length x i)/2 * ‖b w x i‖^2 +
      w.cosine (i+1)/w.radius (i+1)*‖a w x (i+1)‖^2 ≤
        scalar w x i - scalar w x (i+1) := by
  have hh := loss_jump h hi
  rw [inner_sub_right] at hh
  have ht := loss_flight w (h.leg_pos hi)
  unfold scalar at *
  linarith only [hh,ht]

/-- Decreasing. -/
theorem Part.decreasing (h : Part w x l r) (hi : i ∈ Ico l r) :
    scalar w x (i+1) ≤ scalar w x i := by
  have := w.length_pos i
  have := h.leg_pos hi
  have := w.cosine_pos (i+1)
  have := w.radius_pos (i+1)
  exact sub_nonneg.mp (le_trans (by positivity) (h.loss hi))

/-- Antitone. -/
theorem Part.antitone (h : Part w x l r) : AntitoneOn (scalar w x) (Icc l r) := by
  intro i hi j hj hij
  rw [mem_Icc] at hi hj
  obtain ⟨n,hn⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at hj ⊢
    exact (h.decreasing (by rw [mem_Ico]; omega)).trans (ih (by omega) (by omega))

variable (d : Control T)

/-- Step. -/
theorem step (h : Part w x l r) (hi : i ∈ Ico l r) :
    (d.δ/2) * ‖b w x i‖^2 ≤ scalar w x i - scalar w x (i+1) ∧
    w.cosine (i+1)*‖a w x (i+1)‖^2 ≤ d.R * (scalar w x i - scalar w x (i+1)) := by
  have hL := h.leg_pos hi
  have hT := w.length_pos i
  have hc := w.cosine_pos (i+1)
  have hr := w.radius_pos (i+1)
  constructor
  · refine le_trans ?_ (h.loss hi)
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
    linarith only [hL,d.lower w i]
  have he := (le_add_of_nonneg_left
    (by positivity : 0 ≤ (w.length i + length x i)/2 * ‖b w x i‖^2)).trans (h.loss hi)
  rw [div_mul_eq_mul_div,div_le_iff₀' hr] at he
  exact he.trans (mul_le_mul_of_nonneg_right (d.radius _) (sub_nonneg.mpr (h.decreasing hi)))

end Flows.Billiards3D.Section.Polygon
end

/- A definite reference incidence in a common block. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i l r : ℤ} (d : Control T)

/-- Block length, loss coefficient and scalar rate.
The extra flight after the definite incidence bounds the velocity
difference at that collision. -/
def width : ℤ := d.K + 1
/-- Factor. -/
def factor := d.R/d.c + (d.δ/2)⁻¹
/-- Rate. -/
def rate := -log (factor d/(1+factor d)) / width d

/-- Width pos. -/
theorem width_pos : 0 < width d := by unfold width; omega

/-- Factor pos. -/
theorem factor_pos : 0 < factor d := by
  have := d.radius_pos
  have := d.incidence_pos
  have := d.gap.1
  unfold factor
  positivity

/-- Rate pos. -/
theorem rate_pos : 0 < rate d := by
  have hp := factor_pos d
  exact div_pos (neg_pos.mpr (log_neg (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)))) (by exact_mod_cast width_pos d)

/-- Rate identity. -/
theorem rate_identity : exp (-rate d * width d) = factor d / (1+factor d) := by
  have hk : (0:ℝ) < width d := by exact_mod_cast width_pos d
  have hp := factor_pos d
  rw [rate,← neg_div,neg_neg,div_mul_cancel₀ _ hk.ne',exp_log (by positivity)]

/-- Abs scalar. -/
theorem abs_scalar (w : Orbit T) (x : Positions) (i : ℤ) :
    |scalar w x i| ≤ ‖a w x i‖^2 + ‖b w x i‖^2 := by
  rw [scalar,abs_neg]
  apply (abs_real_inner_le_norm _ _).trans
  linarith only [sq_nonneg (‖a w x i‖ - ‖b w x i‖),
    mul_nonneg (norm_nonneg (a w x i)) (norm_nonneg (b w x i))]

/-- Scalar estimate at a definite incidence.
A flight on either side is enough for both signs of the scalar product. -/
theorem at_contact (h : Part w x l r) (hl : l < i) (hr : i < r)
    (hc : d.c ≤ w.cosine i) :
    |scalar w x i| ≤ factor d * (scalar w x l - scalar w x r) := by
  have hd := d.gap.1
  have hp := d.incidence_pos
  have ht := d.radius_pos
  have hx : 0 < d.δ/2 := by positivity
  have hh (k : ℤ) (hk : k ∈ Ico l r) :
      scalar w x k - scalar w x (k+1) ≤ scalar w x l - scalar w x r := by
    rw [mem_Ico] at hk
    exact sub_le_sub
      (h.antitone ⟨le_rfl,by omega⟩ ⟨hk.1,hk.2.le⟩ hk.1)
      (h.antitone ⟨by omega,by omega⟩ ⟨by omega,le_rfl⟩ (by omega))
  have hv : ‖b w x i‖^2 ≤ (d.δ/2)⁻¹ * (scalar w x l - scalar w x r) := by
    rw [← div_eq_inv_mul,le_div_iff₀' hx]
    exact (step d h ⟨hl.le,hr⟩).1.trans (hh i ⟨hl.le,hr⟩)
  have h₁ : i-1 ∈ Ico l r := by rw [mem_Ico]; omega
  have he := (step d h h₁).2.trans (mul_le_mul_of_nonneg_left (hh _ h₁) ht.le)
  rw [sub_add_cancel] at he
  have hq : ‖a w x i‖^2 ≤ (d.R/d.c) * (scalar w x l - scalar w x r) := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hp]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans he
  exact (abs_scalar w x i).trans ((add_le_add hq hv).trans_eq (add_mul _ _ _).symm)

/-- Two directions of contraction over a full block. -/
theorem one_block (h : Part w x l (l+width d)) :
    scalar w x (l+width d) ≤ exp (-rate d * width d) * scalar w x l ∧
    -scalar w x l ≤ exp (-rate d * width d) * (-scalar w x (l+width d)) := by
  obtain ⟨j,hj,hj',hc⟩ := d.hit w l
  have h₁ : j < l+width d := by unfold width; omega
  have ht := at_contact d h hj h₁ hc
  have hu := h.antitone ⟨le_rfl,by omega⟩ ⟨hj.le,h₁.le⟩ hj.le
  have hv := h.antitone ⟨hj.le,h₁.le⟩ ⟨by omega,le_rfl⟩ h₁.le
  have hp := factor_pos d
  rw [rate_identity,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor
  · linarith only [hv,(le_abs_self _).trans ht]
  linarith only [hu,(neg_le_abs _).trans ht]

end Flows.Billiards3D.Section.Polygon
end

/- Iteration of the two scalar inequalities. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i j : ℤ} (d : Control T)

/-- Scalar contraction on an arbitrary stationary segment. -/
theorem contraction (h : Part w x i j) (hij : i ≤ j) :
    scalar w x j ≤ exp (rate d * width d)*exp (-rate d*((j:ℝ)-i))*max (scalar w x i) 0 ∧
    -scalar w x i ≤ exp (rate d * width d)*exp (-rate d*((j:ℝ)-i))*max (-scalar w x j) 0 := by
  constructor
  · exact exponential_steps (width_pos d) (rate_pos d) hij h.antitone
      (fun k hl hr => (one_block d (h.mono hl hr)).1)
  have hm : AntitoneOn (fun k => -scalar w x (-k)) (Icc (-j) (-i)) := by
    intro a ha b hb hab
    rw [mem_Icc] at ha hb
    exact neg_le_neg (h.antitone (by rw [mem_Icc]; omega)
      (by rw [mem_Icc]; omega) (by omega))
  have hs (k : ℤ) (hl : -j ≤ k) (hr : k+width d ≤ -i) :
      -scalar w x (-(k+width d)) ≤ exp (-rate d * width d) * (-scalar w x (-k)) := by
    have hh : Part w x (-(k+width d)) (-(k+width d)+width d) :=
      h.mono (by omega) (by omega)
    simpa only [show -(k+width d)+width d = -k by omega] using (one_block d hh).2
  simpa only [neg_neg,Int.cast_neg,neg_sub_neg] using
    exponential_steps (width_pos d) (rate_pos d) (neg_le_neg hij) hm hs

end Flows.Billiards3D.Section.Polygon
end

/- Infinite half itineraries and finite fixed endpoints. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i j : ℤ}

/-- Scalar bound. -/
theorem scalar_bound (d : Control T) (h : x i ∈ zone T (w.ball i)) :
    |scalar w x i| ≤ 2*d.R*2 := by
  rw [scalar,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((a_bound h).trans (mul_le_mul_of_nonneg_left (d.radius _) (by norm_num)))
      (b_bound _ _ _) (norm_nonneg _) (by have := d.radius_pos; positivity))

/-- Exp zero. -/
theorem exp_zero (d : Control T) {z : ℝ}
    (h : ∀ n : ℕ, z ≤ exp (rate d * width d) * exp (-rate d * n) * (2*d.R*2)) : z ≤ 0 := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-rate d)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (rate_pos d)))
  have ht : Tendsto (fun n : ℕ => exp (rate d * width d)*exp (-rate d*n) * (2*d.R*2))
      atTop (𝓝 0) := by
    simp only [mul_comm (-rate d),exp_nat_mul]
    simpa only [mul_zero,zero_mul] using (hp.const_mul (exp (rate d * width d))).mul_const (2*d.R*2)
  exact ge_of_tendsto' ht h

/-- Finite prescribed endpoint or infinite future. -/
theorem future_sign (d : Control T)
    (h : (∃ j, i ≤ j ∧ Part w x i j ∧ x j = w.q j) ∨ ∀ j, i ≤ j → Part w x i j) :
    0 ≤ scalar w x i := by
  rcases h with ⟨j,hij,ha,he⟩|h
  · have hz : scalar w x j = 0 := by rw [scalar,a,he,sub_self,inner_zero_left,neg_zero]
    exact hz.symm.trans_le (ha.antitone ⟨le_rfl,hij⟩ ⟨hij,le_rfl⟩ hij)
  apply neg_nonpos.mp
  apply exp_zero d
  intro n
  have hh := h (i+n) (by omega)
  have ht := (contraction d hh (by omega)).2
  rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (max_le
    ((neg_le_abs _).trans (scalar_bound d (hh.near _ ⟨by omega,le_rfl⟩)))
    (by have := d.radius_pos; positivity)) (by positivity))

/-- Finite prescribed endpoint or infinite past. -/
theorem past_sign (d : Control T)
    (h : (∃ j, j ≤ i ∧ Part w x j i ∧ x j = w.q j) ∨ ∀ j, j ≤ i → Part w x j i) :
    scalar w x i ≤ 0 := by
  rcases h with ⟨j,hji,ha,he⟩|h
  · have hz : scalar w x j = 0 := by rw [scalar,a,he,sub_self,inner_zero_left,neg_zero]
    exact (ha.antitone ⟨le_rfl,hji⟩ ⟨hji,le_rfl⟩ hji).trans_eq hz
  apply exp_zero d
  intro n
  have hh := h (i-n) (by omega)
  have ht := (contraction d hh (by omega)).1
  rw [Int.cast_sub,Int.cast_natCast,sub_sub_cancel] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (max_le
    ((le_abs_self _).trans (scalar_bound d (hh.near _ ⟨le_rfl,by omega⟩)))
    (by have := d.radius_pos; positivity)) (by positivity))

/-- Initial. -/
theorem initial (d : Control T) (h : Part w x i (i+1)) (hs : 0 ≤ scalar w x (i+1)) :
    ‖b w x i‖ ≤ (d.δ/2)⁻¹ * ‖a w x i‖ := by
  apply extract_norm (half_pos d.gap.1) (norm_nonneg _) (norm_nonneg _)
  exact (step d h ⟨le_rfl,by omega⟩).1.trans ((sub_le_self _ hs).trans
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)))

end Flows.Billiards3D.Section.Polygon
end

/- The minimizing polygon at the join of the two words. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions}

/-- Uniform displacement and velocity at the join. -/
def Close (w : Orbit T) (x : Positions) (t : ℝ) : Prop :=
  ‖a w x 0‖ ≤ t ∧ ‖b w x 0‖ ≤ t

/-- The scalar products at the join. -/
theorem join_inner {t : ℝ} (hp : ‖w.q 0-u.q 0‖ ≤ t) (hv : ‖w.v 0-u.v 0‖ ≤ t)
    (hs : 0 ≤ scalar u x 0) :
    -scalar w x 0 ≤ ‖a w x 0‖ * t + t * ‖b u x 0‖ := by
  have hq : ‖a w x 0-a u x 0‖ ≤ t := by
    rw [a,a,sub_sub_sub_cancel_left,norm_sub_rev]
    exact hp
  have hb : ‖b w x 0-b u x 0‖ ≤ t := by
    rw [b,b,sub_sub_sub_cancel_left,norm_sub_rev]
    exact hv
  have h₁ := ((le_abs_self _).trans
    (abs_real_inner_le_norm (a w x 0) (b w x 0-b u x 0))).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have h₂ := ((le_abs_self _).trans
    (abs_real_inner_le_norm (a w x 0-a u x 0) (b u x 0))).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  rw [inner_sub_right] at h₁
  rw [inner_sub_left] at h₂
  unfold scalar at *
  linarith only [h₁,h₂,hs]

/-- Combine join. -/
theorem combine_join {a b c e A B t : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 ≤ t)
    (hp : c ≤ a+t) (hp' : a ≤ (1+B)*t) (huu : b ≤ e+t) (hv' : e ≤ A*((1+B)*t+t)) :
    (a ≤ (1+A)*(2+B)*t ∧ b ≤ (1+A)*(2+B)*t) ∧
    (c ≤ (1+A)*(2+B)*t ∧ e ≤ (1+A)*(2+B)*t) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [ht,hp,hp',huu,hv',mul_nonneg ha.le ht,mul_nonneg hb.le ht,
      mul_nonneg (mul_nonneg ha.le hb.le) ht]

/-- Small join. -/
theorem small_join {A R e t y z f g : ℝ} (ha : 0 < A) (hr : 0 < R)
    (he : 0 < e) (ht : 0 ≤ t) (hy : 0 ≤ y) (hs : f ≤ 0)
    (hd : e*y^2 ≤ R*(f-g)) (hm : -g ≤ y*t + t*z) (hvel : z ≤ A*(y+t)) :
    y ≤ (1+e⁻¹*(R*(1+2*A)))*t := by
  rcases le_total y t with h|h
  · exact h.trans (le_mul_of_one_le_left ht (le_add_of_nonneg_right (by positivity)))
  have hh := mul_le_mul_of_nonneg_left
    (hvel.trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) ha.le)) ht
  have hb : e*y^2 ≤ (R*(1+2*A)*t)*y := by
    linarith only [hd,mul_le_mul_of_nonneg_left hs hr.le,
      mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left hh hr.le]
  have hz := extract_norm he hy (by positivity) hb
  linarith only [ht,hz]

variable (d : Control T)

include d in
/-- A uniform estimate at collision zero.
The change of velocity there is still allowed to vanish. -/
theorem join_bound {e : ℝ} (he : 0 < e) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ (w u : Orbit T) (x : Positions) (t : ℝ),
      e ≤ w.cosine 0 → ‖w.q 0-u.q 0‖ ≤ t → ‖w.v 0-u.v 0‖ ≤ t →
      Part w x (-1) 0 → scalar w x (-1) ≤ 0 →
      Part u x 0 1 → 0 ≤ scalar u x 1 →
      Close w x (J*t) ∧ Close u x (J*t) := by
  let A := (d.δ/2)⁻¹
  let B := e⁻¹ * (d.R*(1+2*A))
  let J := (1+A)*(2+B)
  have ha : 0 < A := inv_pos.mpr (half_pos d.gap.1)
  have hr := d.radius_pos
  have hb : 0 < B := by unfold B; positivity
  have hj : 1 ≤ J := by
    unfold J
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right ha.le) (by linarith only [hb])
  refine ⟨J,hj,fun w u x t hc hq hv h₁ hs h₂ hs' => ?_⟩
  have ht := (norm_nonneg _).trans hq
  have hu := hs'.trans (h₂.decreasing (i := 0) (by simp : (0:ℤ) ∈ Ico 0 1))
  have hm := join_inner (w := w) (u := u) (x := x) hq hv hu
  have hl := (step d (i := -1) h₁ (by simp : (-1:ℤ) ∈ Ico (-1) 0)).2
  rw [neg_add_cancel] at hl
  have hd := (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖a w x 0‖)).trans hl
  have hp : ‖a u x 0‖ ≤ ‖a w x 0‖ + t := by
    have hh : a u x 0 = a w x 0 + (w.q 0-u.q 0) := by unfold a; abel
    rw [hh]
    exact (norm_add_le _ _).trans (add_le_add_right hq _)
  have hvel : ‖b u x 0‖ ≤ A*(‖a w x 0‖+t) :=
    (initial d (i := 0) h₂ hs').trans (mul_le_mul_of_nonneg_left hp ha.le)
  have hp' : ‖a w x 0‖ ≤ (1+B)*t :=
    small_join ha hr he ht (norm_nonneg _) hs hd hm hvel
  have huu : ‖b w x 0‖ ≤ ‖b u x 0‖ + t := by
    have hh : b w x 0 = b u x 0 - (w.v 0-u.v 0) := by unfold b; abel
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add_right hv _)
  have hv' := hvel.trans (mul_le_mul_of_nonneg_left (add_le_add_left hp' _) ha.le)
  unfold Close
  exact combine_join ha hb ht hp hp' huu hv'

end Flows.Billiards3D.Section.Polygon
end
