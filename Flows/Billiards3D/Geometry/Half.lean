import Flows.Billiards3D.Geometry.Iteration

/-! # the common itinerary(iii)–(iv). Upper bounds at the initial and final positions -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Velocity after a common reflection. -/
theorem Agree.turn (h : Agree w u A) (hj : i+1 ∈ A) :
    ‖dv w u (i+1)‖ ≤ 3*‖dv w u i‖ + 4*(w.radius (i+1))⁻¹*‖dq w u (i+1)‖ := by
  let n := w.normal (i+1)
  let m := u.normal (i+1)
  let x := w.cosine (i+1)
  let y := u.cosine (i+1)
  have hp : ‖m-n‖ = (w.radius (i+1))⁻¹*‖dq w u (i+1)‖ := by
    unfold m n Orbit.normal dq
    rw [h.radius hj,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (w.radius_pos _))]
  have ht : y-x = -(⟪dv w u i,m⟫ + ⟪w.v i,m-n⟫) := by
    unfold y x m n dv
    rw [inner_sub_left,inner_sub_right,u.incoming_cosine,w.incoming_cosine]
    ring
  have hc : |y-x| ≤ ‖dv w u i‖ + ‖m-n‖ := by
    rw [ht,abs_neg]
    have h₁ := abs_real_inner_le_norm (dv w u i) m
    have h₂ := abs_real_inner_le_norm (w.v i) (m-n)
    rw [show ‖m‖ = 1 from u.normal_unit _,mul_one] at h₁
    rw [w.v_unit,one_mul] at h₂
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have he : dv w u (i+1) = dv w u i + ((2*(y-x)) • m + (2*x) • (m-n)) := by
    unfold dv y x m n
    rw [u.reflection,w.reflection,mul_sub,sub_smul,smul_sub]
    abel
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans ?_
  rw [norm_smul,norm_smul,show ‖m‖ = 1 from u.normal_unit _,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (show 0 < x from w.cosine_pos _)]
  have hs := mul_le_mul_of_nonneg_right (show x ≤ 1 from w.cosine_le_one _) (norm_nonneg (m-n))
  rw [hp] at hc hs ⊢
  linarith only [hc,hs]

/-- Inverse radius bound. -/
theorem inverse_radius_bound (T : Table) : ∃ R : ℝ, 0 < R ∧ ∀ j, (T.radius j)⁻¹ ≤ R := by
  obtain ⟨R,hR⟩ := (Set.finite_range (fun i => (T.radius i)⁻¹)).bddAbove
  exact ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun j =>
    (hR (mem_range_self j)).trans (le_max_left _ _)⟩

/-- Extract norm. -/
theorem extract_norm {δ x y : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : δ * x^2 ≤ y*x) : x ≤ δ⁻¹*y := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he]
    positivity
  rw [← div_eq_inv_mul,le_div_iff₀' hd]
  exact (mul_le_mul_iff_left₀ hp).mp (by linarith only [h])

namespace Control

variable (d : Control T)

/-- Control by the initial position for a common future. -/
theorem initial (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (hs : 0 ≤ D w u (i+1)) : ‖dv w u i‖ ≤ d.δ⁻¹*‖dq w u i‖ := by
  have ht := (d.step h hi hj).1
  rw [← div_eq_inv_mul,le_div_iff₀' d.gap.1] at ht
  apply extract_norm d.gap.1 (norm_nonneg _) (norm_nonneg _)
  have hk := (neg_le_abs _).trans (abs_real_inner_le_norm (dq w u i) (dv w u i))
  unfold D at ht hs
  linarith only [ht,hk,hs]

/-- Control by the endpoint position for a common past.
Before the last reflection the flight term alone controls the velocity. -/
theorem last (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (hs : D w u i ≤ 0) :
    ‖dv w u i‖ ≤ d.δ⁻¹*‖dq w u (i+1)‖ ∧
    ‖dv w u (i+1)‖ ≤ (3*d.δ⁻¹+4*(w.radius (i+1))⁻¹)*‖dq w u (i+1)‖ ∧
    (w.cosine (i+1)+u.cosine (i+1))/w.radius (i+1) * ‖dq w u (i+1)‖^2 ≤
      ⟪dq w u (i+1),dv w u (i+1)⟫ := by
  have hb : d.δ * ‖dv w u i‖^2 ≤
      (w.length i + u.length i)/2 * ‖dv w u i‖^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [d.lower w i,d.lower u i]) (sq_nonneg _)
  have he := h.energy hi hj
  have hc := h.reflect hj
  rw [inner_sub_right] at hc
  have hv : ‖dv w u i‖ ≤ d.δ⁻¹*‖dq w u (i+1)‖ := by
    apply extract_norm d.gap.1 (norm_nonneg _) (norm_nonneg _)
    have hl := (le_abs_self _).trans (abs_real_inner_le_norm (dq w u (i+1)) (dv w u i))
    unfold D at he hs
    linarith only [hb,he,hc,hl,hs]
  refine ⟨hv,?_,?_⟩
  · linarith only [hv,h.turn hj]
  have hl := (h.losses hi hj).2
  unfold D at hl hs
  linarith only [hl,hs]

end Control
end Flows.Billiards3D.Section
end

/- Endpoint estimates on intervals with a sign condition. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

/-- Converting two square bounds to a weighted estimate. -/
theorem weighted_bound {x y z c V W r t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h₁ : x^2 ≤ V * (exp (-r*t) * z^2)) (h₂ : c*y^2 ≤ W * (exp (-r*t) * z^2)) :
    x + √c * y ≤ √(2*(V+W)) * exp (-(r/2)*t) * z := by
  have hr : 0 ≤ √(2*(V+W)) * exp (-(r/2)*t) * z := by positivity
  apply (sq_le_sq₀ (by positivity) hr).mp
  have ha : (√c * y)^2 = c*y^2 := by rw [mul_pow,Real.sq_sqrt hc]
  have hb : exp (-(r/2)*t)^2 = exp (-r*t) := by
    rw [sq,← exp_add]
    congr 1
    ring
  have hs : 2*(V+W) ≤ √(2*(V+W))^2 := by
    rcases le_total 0 (2*(V+W)) with h|h
    · exact (Real.sq_sqrt h).symm.le
    exact h.trans (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ exp (-r*t) * z^2 by positivity)
  rw [mul_pow,mul_pow,hb]
  linarith only [ha,h₁,h₂,h₃,sq_nonneg (x - √c*y)]

variable {T : Table} {w u : Orbit T} {i k : ℤ}

/-- A position bound for the scalar quantity. -/
theorem position_bound {J : ℝ} (hv : ‖dv w u i‖ ≤ J*‖dq w u i‖) :
    |D w u i| ≤ J * ‖dq w u i‖^2 := by
  rw [D,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hv
    (norm_nonneg _)).trans_eq (by ring))

namespace Control
variable (d : Control T)

/-- Growth. -/
def growth := exp (d.rate*d.K)
/-- Penalty. -/
def penalty := exp (d.rate*d.K)*exp d.rate

/-- Positive. -/
theorem positive : 0 < d.growth := exp_pos _

/-- Penalty pos. -/
theorem penalty_pos : 0 < d.penalty := mul_pos (exp_pos _) (exp_pos _)

/-- Elapsed. -/
theorem elapsed (i k : ℤ) :
    d.growth * exp (-d.rate*((k:ℝ)-1-i)) =
      d.penalty * exp (-d.rate*((k:ℝ)-i)) := by
  unfold growth penalty
  rw [mul_assoc,← exp_add,← exp_add,← exp_add]
  congr 1
  ring

/-- Forward decay, including the first collision. -/
theorem forward_bound (h : Agree w u (Icc i (k+1))) (hik : i ≤ k)
    (hs : 0 ≤ D w u (k+1)) :
    ‖dv w u k‖ + √(w.cosine k + u.cosine k)*‖dq w u k‖ ≤
      √(2*(d.δ⁻¹*d.growth*d.δ⁻¹+(2+d.R*d.penalty*d.δ⁻¹))) *
        exp (-(d.rate/2)*((k:ℝ)-i)) * ‖dq w u i‖ := by
  have hd := d.gap.1
  have hr := d.radius_pos
  have hp := d.penalty_pos
  have h₀ : i ∈ Icc i (k+1) := ⟨le_rfl,by omega⟩
  have h₁ : i+1 ∈ Icc i (k+1) := ⟨by omega,by omega⟩
  have h₂ : k ∈ Icc i (k+1) := ⟨hik,by omega⟩
  have h₃ : k+1 ∈ Icc i (k+1) := ⟨by omega,le_rfl⟩
  have ht := d.initial h h₀ h₁ (hs.trans (h.antitone h₁ h₃ h₁.2))
  have hx := (le_abs_self _).trans (position_bound ht)
  have hu := hs.trans (h.antitone h₀ h₃ h₀.2)
  have hv (l : ℤ) (hl : i ≤ l) (hl' : l ≤ k+1) :
      D w u l ≤ d.growth * exp (-d.rate*((l:ℝ)-i)) * (d.δ⁻¹ * ‖dq w u i‖^2) := by
    have he := (d.scalar (h.mono (Icc_subset_Icc le_rfl hl')) hl).1
    rw [max_eq_left hu] at he
    exact he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  refine weighted_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (add_nonneg (w.cosine_pos _).le (u.cosine_pos _).le) ?_ ?_
  · have hh := (d.step h h₂ h₃).1.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ hs).trans (hv k hik h₂.2)) (inv_nonneg.mpr hd.le))
    exact hh.trans_eq (by ring)
  rcases hik.eq_or_lt with rfl | hlt
  · rw [sub_self,mul_zero,exp_zero,one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have he := add_le_add (w.cosine_le_one i) (u.cosine_le_one i)
    have hh : 0 ≤ d.R*d.penalty*d.δ⁻¹ := by positivity
    exact he.trans (by linarith only [hh])
  have hm : k-1 ∈ Icc i (k+1) := ⟨by omega,by omega⟩
  have hq := (d.step h hm (by simpa only [sub_add_cancel] using h₂)).2
  rw [sub_add_cancel] at hq
  have hh := (hv (k-1) hm.1 hm.2)
  rw [Int.cast_sub,Int.cast_one,d.elapsed] at hh
  have hl := hs.trans (h.antitone h₂ h₃ h₂.2)
  refine (hq.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hl).trans hh) hr.le)).trans ?_
  have hn : 0 ≤ exp (-d.rate*((k:ℝ)-i)) * ‖dq w u i‖^2 := by positivity
  linarith only [hn]

/-- Backward decay.
The incoming velocity at collision i+1 is the outgoing velocity at i. -/
theorem backward_bound (h : Agree w u (Icc i (k+1))) (hik : i ≤ k)
    (hs : D w u i ≤ 0) {J : ℝ} (hv : ‖dv w u (k+1)‖ ≤ J*‖dq w u (k+1)‖) :
    ‖dv w u i‖ + √(w.cosine (i+1) + u.cosine (i+1))*‖dq w u (i+1)‖ ≤
      √(2*(d.δ⁻¹*d.growth*J+d.R*d.growth*J)) * exp (-(d.rate/2)*((k:ℝ)-i)) *
      ‖dq w u (k+1)‖ := by
  have h₀ : i ∈ Icc i (k+1) := ⟨le_rfl,by omega⟩
  have h₁ : i+1 ∈ Icc i (k+1) := ⟨by omega,by omega⟩
  have h₂ : k+1 ∈ Icc i (k+1) := ⟨by omega,le_rfl⟩
  have hx := (neg_le_abs _).trans (position_bound hv)
  have hu := (h.antitone h₀ h₂ h₀.2).trans hs
  have he := (d.scalar (h.mono (Icc_subset_Icc h₁.1 le_rfl)) h₁.2).2
  rw [max_eq_left (neg_nonneg.mpr hu),Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hle := (show D w u i - D w u (i+1) ≤ -D w u (i+1) by linarith only [hs]).trans hh
  refine weighted_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (add_nonneg (w.cosine_pos _).le (u.cosine_pos _).le) ?_ ?_
  · refine ((d.step h h₀ h₁).1.trans
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr d.gap.1.le))).trans_eq ?_
    unfold growth
    ring
  refine ((d.step h h₀ h₁).2.trans (mul_le_mul_of_nonneg_left hle d.radius_pos.le)).trans_eq ?_
  unfold growth
  ring

end Control
end Flows.Billiards3D.Section
end

/- the common itinerary(iii) and (iv). One constant for all finite and infinite ends. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {i k : ℤ}

/-- One-sided agreement.
For a finite future the last positions coincide. For a finite past
the first positions coincide. The two half itineraries are unrestricted. -/
def Future (w u : Orbit T) (i k : ℤ) : Prop :=
  Agree w u (Ici i) ∨ ∃ j : ℤ, k < j ∧ Agree w u (Icc i j) ∧ dq w u j = 0

/-- Past. -/
def Past (w u : Orbit T) (i k : ℤ) : Prop :=
  Agree w u (Iic (k+1)) ∨ ∃ j : ℤ, j ≤ i ∧ Agree w u (Icc j (k+1)) ∧ dq w u j = 0

/-- Sign. -/
theorem Future.sign (h : Future w u i k) (hT : T.FiniteHorizon) (hik : i ≤ k) :
    Agree w u (Icc i (k+1)) ∧ 0 ≤ D w u (k+1) := by
  rcases h with h|⟨j,hj,ha,hq⟩
  · exact ⟨h.mono Icc_subset_Ici_self,
      (h.mono (Ici_subset_Ici.mpr (by omega : i ≤ k+1))).future_sign hT⟩
  have ht : D w u j = 0 := by rw [D,hq,inner_zero_left,neg_zero]
  exact ⟨ha.mono (Icc_subset_Icc le_rfl (by omega)),ht.symm.trans_le
    (ha.antitone ⟨by omega,by omega⟩ ⟨by omega,le_rfl⟩ (by omega))⟩

/-- Sign. -/
theorem Past.sign (h : Past w u i k) (hT : T.FiniteHorizon) (hik : i ≤ k) :
    Agree w u (Icc i (k+1)) ∧ D w u i ≤ 0 := by
  rcases h with h|⟨j,hj,ha,hq⟩
  · exact ⟨h.mono Icc_subset_Iic_self,
      (h.mono (Iic_subset_Iic.mpr (by omega : i ≤ k+1))).past_sign hT⟩
  have ht : D w u j = 0 := by rw [D,hq,inner_zero_left,neg_zero]
  exact ⟨ha.mono (Icc_subset_Icc hj le_rfl),
    (ha.antitone ⟨le_rfl,by omega⟩ ⟨hj,by omega⟩ hj).trans_eq ht⟩

/-- the common itinerary(iii) and (iv).
The later endpoint of the backward estimate has index k+1.
The time difference in both estimates is k-i. -/
theorem sides (d : Control T) (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w u : Orbit T) (i k : ℤ), i ≤ k →
      (Future w u i k →
        ‖dv w u k‖ + √(w.cosine k + u.cosine k)*‖dq w u k‖ ≤
          C * exp (-(d.rate/2)*((k:ℝ)-i)) * ‖dq w u i‖) ∧
      (Past w u i k →
        (w.cosine (k+1)+u.cosine (k+1))/w.radius (k+1)*‖dq w u (k+1)‖^2 ≤
          ⟪dq w u (k+1),dv w u (k+1)⟫ ∧
        ‖dv w u (k+1)‖ ≤ C*‖dq w u (k+1)‖ ∧
        ‖dv w u i‖ + √(w.cosine (i+1) + u.cosine (i+1))*‖dq w u (i+1)‖ ≤
          C * exp (-(d.rate/2)*((k:ℝ)-i)) * ‖dq w u (k+1)‖) := by
  obtain ⟨R,_,hR⟩ := inverse_radius_bound T
  let J := 3*d.δ⁻¹+4*R
  let B := √(2*(d.δ⁻¹*d.growth*J+d.R*d.growth*J))
  let F := √(2*(d.δ⁻¹*d.growth*d.δ⁻¹+(2+d.R*d.penalty*d.δ⁻¹)))
  let C := max 1 (max J (max F B))
  have hj : J ≤ C := by unfold C; simp [le_max_iff]
  have hf : F ≤ C := by unfold C; simp [le_max_iff]
  have hb : B ≤ C := by unfold C; simp [le_max_iff]
  refine ⟨C,le_max_left _ _,fun w u i k hik => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨ha,hs⟩ := h.sign hT hik
    exact (d.forward_bound ha hik hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (exp_pos _).le) (norm_nonneg _))
  intro h
  obtain ⟨ha,hs⟩ := h.sign hT hik
  have hk : k ∈ Icc i (k+1) := ⟨hik,by omega⟩
  obtain ⟨_,hv,hq⟩ := d.last ha hk ⟨by omega,le_rfl⟩
    ((ha.antitone ⟨le_rfl,by omega⟩ hk hik).trans hs)
  have hv' : ‖dv w u (k+1)‖ ≤ J * ‖dq w u (k+1)‖ := by
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hR _) (by norm_num)) _
  exact ⟨hq,hv'.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _)),
    (d.backward_bound ha hik hs hv').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (exp_pos _).le) (norm_nonneg _))⟩

end Flows.Billiards3D.Section
end
