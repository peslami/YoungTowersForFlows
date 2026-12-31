import Flows.Billiards3D.Geometry.Half

/-! # Recover the full distance from a projected chord -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {A : Set ℤ} {i : ℤ}

/-- A chord and its normal component. -/
theorem Agree.chord (h : Agree w u A) (hi : i ∈ A) :
    ‖dq w u i‖^2 = 2*w.radius i * (-⟪dq w u i,w.normal i⟫) := by
  unfold dq Orbit.normal
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,
    w.radial_norm,u.radial_norm,h.radius hi]
  have hp := w.radius_pos i
  field_simp
  ring

/-- Projection along the outgoing velocity. -/
theorem Agree.chord_bound (h : Agree w u A) (hi : i ∈ A) :
    ‖dq w u i‖^2 ≤ 2*w.radius i * (‖transverse (w.v i) (dq w u i)‖ +
      w.cosine i * ‖dq w u i‖) := by
  rw [h.chord hi]
  refine mul_le_mul_of_nonneg_left ?_ (by have := w.radius_pos i; positivity)
  have hp := (neg_le_abs _).trans
    (abs_real_inner_le_norm (transverse (w.v i) (dq w u i)) (w.normal i))
  rw [w.normal_unit,mul_one] at hp
  have hv := (neg_le_abs _).trans (abs_real_inner_le_norm (w.v i) (dq w u i))
  rw [w.v_unit,one_mul] at hv
  have hc := mul_le_mul_of_nonneg_left hv (w.cosine_pos i).le
  unfold transverse at hp ⊢
  unfold Orbit.cosine at hc ⊢
  rw [inner_sub_left,real_inner_smul_left] at hp
  linarith only [hc,hp]

namespace Control
variable (d : Control T)

/-- Fourth chord. -/
theorem fourth_chord (h : Agree w u A) (hi : i ∈ A) :
    ‖dq w u i‖^4 ≤ 8*d.R^2 * (‖transverse (w.v i) (dq w u i)‖^2 +
      w.cosine i^2 * ‖dq w u i‖^2) := by
  have hc := w.cosine_pos i
  have ha := (h.chord_bound hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.radius (w.ball i).1) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity))
  have hs := pow_le_pow_left₀ (sq_nonneg _) ha 2
  have ht := mul_nonneg (sq_nonneg d.R)
    (sq_nonneg (‖transverse (w.v i) (dq w u i)‖ - w.cosine i*‖dq w u i‖))
  linarith only [hs,ht]

end Control
end Flows.Billiards3D.Section
end

/- One common block and the reflection just before it. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Control

variable {T : Table} (d : Control T) {w u : Orbit T} {i : ℤ}

/-- Coefficient for the full chord. -/
def coefficient := 8 * (8*d.R^2*(d.factor+d.R) + 4*d.factor)

/-- Coefficient pos. -/
theorem coefficient_pos : 0 < d.coefficient := by
  have hr := d.radius_pos
  have hf := zero_lt_one.trans_le d.factor_one
  unfold coefficient
  positivity

/-- Fourth sum. -/
theorem fourth_sum (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have hs : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hs 2,sq_nonneg (x^2-y^2)]

/-- The full chord and velocity in terms of the scalar product. -/
theorem fourth (h : Agree w u (Icc (i-1) (i+d.K))) :
    (‖dq w u i‖ + ‖dv w u i‖)^4 ≤ d.coefficient*(D w u (i-1) - D w u (i+d.K)) := by
  have hl : i-1 ∈ Icc (i-1) (i+d.K) := ⟨le_rfl,by omega⟩
  have hi : i ∈ Icc (i-1) (i+d.K) := ⟨by omega,by omega⟩
  have hr : i+d.K ∈ Icc (i-1) (i+d.K) := ⟨by omega,le_rfl⟩
  have hc := (d.step h hl (by simpa only [sub_add_cancel] using hi)).2
  rw [sub_add_cancel] at hc
  have hc' : w.cosine i^2 ≤ w.cosine i + u.cosine i := by
    have hp := (w.cosine_pos i).le
    linarith only [mul_le_mul_of_nonneg_left (w.cosine_le_one i) hp,u.cosine_pos i]
  have hq := (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans
    (hc.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (h.antitone hi hr hi.2) _) d.radius_pos.le))
  have hd := (d.drop (h.mono (Icc_subset_Icc hi.1 le_rfl))).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (h.antitone hl hi hi.1) _)
      (zero_le_one.trans d.factor_one))
  have ht : ‖transverse (w.v i) (dq w u i)‖^2 ≤
      d.factor * (D w u (i-1) - D w u (i+d.K)) := by
    linarith only [hd,sq_nonneg ‖dv w u i‖,abs_nonneg (D w u i)]
  have hv : ‖dv w u i‖^2 ≤ d.factor * (D w u (i-1) - D w u (i+d.K)) := by
    linarith only [hd,sq_nonneg ‖transverse (w.v i) (dq w u i)‖,abs_nonneg (D w u i)]
  have hq' := (d.fourth_chord h hi).trans
    (mul_le_mul_of_nonneg_left (add_le_add ht hq) (by positivity))
  have hv' := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (dv_bound w u i) 2)
    hv (sq_nonneg _) (sq_nonneg _)
  refine (fourth_sum _ _).trans ?_
  unfold coefficient
  linarith only [hq',hv']

end Flows.Billiards3D.Section.Control
end

/- Exponential estimate centered at any integer index. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Control

variable {T : Table} (d : Control T) {w u : Orbit T} {i n : ℤ}

/-- Two sides of an interior block. -/
theorem interior (h : Agree w u (Icc (i-n) (i+n))) (hn : (d.K:ℤ) ≤ n) :
    D w u (i-1) - D w u (i+d.K) ≤ d.growth^2 * (8*d.R) * exp (-d.rate*n) := by
  have hk := d.one
  have hr := d.radius_pos
  have hg := d.positive
  have hl := (d.scalar (h.mono (Icc_subset_Icc le_rfl (by omega : i-1 ≤ i+n)))
    (by omega)).1
  have hu := (d.scalar (h.mono (Icc_subset_Icc (by omega : i-n ≤ i+d.K) le_rfl))
    (by omega)).2
  have hb : exp (d.rate*d.K) * exp (-d.rate * (↑(i-1) - (↑(i-n) : ℝ))) ≤
      d.growth^2 * exp (-d.rate*n) := by
    unfold growth
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (1:ℝ) ≤ d.K)
      d.rate_pos.le]
  have hc : exp (d.rate*d.K) * exp (-d.rate * (↑(i+n) - (↑(i+d.K) : ℝ))) ≤
      d.growth^2 * exp (-d.rate*n) := by
    unfold growth
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    push_cast
    exact le_of_eq (by ring)
  have ha := hl.trans (mul_le_mul hb
    (max_le ((le_abs_self _).trans (D_bound w u d.radius _)) (by positivity))
    (le_max_right _ _) (by positivity))
  have ha' := hu.trans (mul_le_mul hc
    (max_le ((neg_le_abs _).trans (D_bound w u d.radius _)) (by positivity))
    (le_max_right _ _) (by positivity))
  linarith only [ha,ha']

/-- An exponential bound at the middle index. -/
theorem center :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w u : Orbit T) (i n : ℤ), 0 ≤ n →
      Agree w u (Icc (i-n) (i+n)) →
      ‖dq w u i‖ + ‖dv w u i‖ ≤ C * exp (-(d.rate/4)*n) := by
  let M := d.coefficient * (d.growth^2 * (8*d.R))
  let A := √(√M)
  let B := (2*d.R + 2) * exp (d.rate/4*d.K)
  let C := max 1 (max A B)
  have hm : 0 ≤ M := by
    have := d.radius_pos
    have := d.coefficient_pos
    unfold M
    positivity
  have ha : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,fun w u i n _ h => ?_⟩
  rcases le_total (d.K:ℤ) n with hn|hn
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    have he : exp (-(d.rate/4)*(n:ℝ))^4 = exp (-d.rate*n) := by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq,sq,← exp_add,← exp_add]
      congr 1
      ring
    have he' : A^4 = M := by
      unfold A
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hm]
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold A; positivity)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow,he,he']
    have hk := d.one
    have ht := d.fourth (h.mono (Icc_subset_Icc (by omega : i-n ≤ i-1)
      (by omega : i+d.K ≤ i+n)))
    exact ht.trans ((mul_le_mul_of_nonneg_left (d.interior h hn)
      d.coefficient_pos.le).trans_eq (by unfold M; ring))
  refine (add_le_add (dq_bound w u d.radius i) (dv_bound w u i)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_pos _).le))
  unfold B
  rw [mul_assoc,← exp_add]
  refine le_mul_of_one_le_right (by have := d.radius_pos; positivity)
    (one_le_exp_iff.mpr ?_)
  have hp := mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (n:ℝ) ≤ d.K) d.rate_pos.le
  linarith only [hp]

end Flows.Billiards3D.Section.Control
end

/- The common interval may be unbounded in either direction. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

/-- the common itinerary(ii), all three intervals. -/
theorem distance (d : Control T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w u : Orbit T) (l i r : ℤ), l ≤ i → i ≤ r →
      (Agree w u (Icc l r) →
        ‖dq w u i‖ + ‖dv w u i‖ ≤ C *
          (exp (-(d.rate/4)*((i:ℝ)-l)) + exp (-(d.rate/4)*((r:ℝ)-i)))) ∧
      (Agree w u (Ici l) →
        ‖dq w u i‖ + ‖dv w u i‖ ≤ C * exp (-(d.rate/4)*((i:ℝ)-l))) ∧
      (Agree w u (Iic r) →
        ‖dq w u i‖ + ‖dv w u i‖ ≤ C * exp (-(d.rate/4)*((r:ℝ)-i))) := by
  obtain ⟨C,hC,hc⟩ := d.center
  have hp := zero_le_one.trans hC
  refine ⟨C,hC,fun w u l i r hl hr => ⟨?_,?_,?_⟩⟩
  · intro h
    rcases le_total (i-l) (r-i) with ha|ha
    · have hs := hc w u i (i-l) (by omega)
        (h.mono (Icc_subset_Icc (by omega) (by omega)))
      rw [Int.cast_sub] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) hp)
    have hs := hc w u i (r-i) (by omega)
      (h.mono (Icc_subset_Icc (by omega) (by omega)))
    rw [Int.cast_sub] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) hp)
  · intro h
    have hs := hc w u i (i-l) (by omega) (h.mono (by
      intro k hk
      rw [mem_Icc] at hk
      rw [mem_Ici]
      omega))
    rwa [Int.cast_sub] at hs
  intro h
  have hs := hc w u i (r-i) (by omega) (h.mono (by
    intro k hk
    rw [mem_Icc] at hk
    rw [mem_Iic]
    omega))
  rwa [Int.cast_sub] at hs

end Flows.Billiards3D.Section
end

/- Common constants for (ii)–(iv). -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

/-- The three exponential estimates for a fixed table. -/
structure PairRates (T : Table) (C lam : ℝ) : Prop where
  one : 1 ≤ C
  positive : 0 < lam
  interval : ∀ (w u : Orbit T) (l i r : ℤ), l ≤ i → i ≤ r → Agree w u (Icc l r) →
    ‖dq w u i‖ + ‖dv w u i‖ ≤ C * (exp (-lam*((i:ℝ)-l)) + exp (-lam*((r:ℝ)-i)))
  future : ∀ (w u : Orbit T) (l i : ℤ), l ≤ i → Agree w u (Ici l) →
    ‖dq w u i‖ + ‖dv w u i‖ ≤ C * exp (-lam*((i:ℝ)-l))
  past : ∀ (w u : Orbit T) (i r : ℤ), i ≤ r → Agree w u (Iic r) →
    ‖dq w u i‖ + ‖dv w u i‖ ≤ C * exp (-lam*((r:ℝ)-i))
  right : ∀ (w u : Orbit T) (i k : ℤ), i ≤ k → Future w u i k →
    ‖dv w u k‖ + √(w.cosine k + u.cosine k)*‖dq w u k‖ ≤
      C * exp (-lam*((k:ℝ)-i)) * ‖dq w u i‖
  left : ∀ (w u : Orbit T) (i k : ℤ), i ≤ k → Past w u i k →
    (w.cosine (k+1)+u.cosine (k+1))/w.radius (k+1)*‖dq w u (k+1)‖^2 ≤
      ⟪dq w u (k+1),dv w u (k+1)⟫ ∧
    ‖dv w u (k+1)‖ ≤ C*‖dq w u (k+1)‖ ∧
    ‖dv w u i‖ + √(w.cosine (i+1) + u.cosine (i+1))*‖dq w u (i+1)‖ ≤
      C * exp (-lam*((k:ℝ)-i)) * ‖dq w u (k+1)‖

/-- One constant and rate for distance and endpoint estimates. -/
theorem pair_rates_of_incidence {T : Table} (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ C lam, PairRates T C lam := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT hc
  obtain ⟨A,hA,ha⟩ := distance d
  obtain ⟨B,hB,hb⟩ := sides d hT
  let C := max A B
  have hp : A ≤ C := le_max_left _ _
  have hq : B ≤ C := le_max_right _ _
  have hr := d.rate_pos
  have he (i k : ℤ) (hik : i ≤ k) :
      B * exp (-(d.rate/2)*((k:ℝ)-i)) ≤ C * exp (-(d.rate/4)*((k:ℝ)-i)) :=
    mul_le_mul hq (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr])
      (sub_nonneg.mpr (by exact_mod_cast hik)))) (exp_pos _).le
        ((zero_le_one.trans hB).trans hq)
  refine ⟨C,d.rate/4,hA.trans hp,by positivity,?_,?_,?_,?_,?_⟩
  · intro w u l i r hl hr h
    exact ((ha w u l i r hl hr).1 h).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  · intro w u l i hl h
    exact ((ha w u l i i hl le_rfl).2.1 h).trans
      (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  · intro w u i r hr h
    exact ((ha w u i i r le_rfl hr).2.2 h).trans
      (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  · intro w u i k hik h
    exact ((hb w u i k hik).1 h).trans
      (mul_le_mul_of_nonneg_right (he i k hik) (norm_nonneg _))
  intro w u i k hik h
  obtain ⟨h₁,h₂,h₃⟩ := (hb w u i k hik).2 h
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right (he i k hik) (norm_nonneg _))⟩

end Flows.Billiards3D.Section
end
