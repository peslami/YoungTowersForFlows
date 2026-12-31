import Flows.Billiards3D.Geometry.Chord

/-! # A cubic error on one flight, including the reflection -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {A : Set ℤ} {i : ℤ}

/-- Pairing with the mean velocity. -/
def pairingAt (w u : Orbit T) (i : ℤ) := ⟪w.v i + u.v i,dq w u i⟫/2

/-- Pairingat bound. -/
theorem pairingAt_bound (w u : Orbit T) (i : ℤ) :
    |pairingAt w u i| ≤ ‖dq w u i‖ := by
  have hx := norm_add_le (w.v i) (u.v i)
  rw [w.v_unit,u.v_unit] at hx
  have hy := (abs_real_inner_le_norm (w.v i + u.v i) (dq w u i)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [pairingAt,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hy]

/-- Flight time difference bounded by the endpoint displacements. -/
theorem Agree.time (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    |diff w u i| ≤ ‖dq w u i‖ + ‖dq w u (i+1)‖ := by
  have hu (a : Orbit T) : ‖a.length i • a.v i‖ = a.length i := by
    rw [norm_smul,a.v_unit,mul_one,Real.norm_eq_abs,abs_of_pos (a.length_pos i)]
  have ht := abs_norm_sub_norm_le (u.length i • u.v i) (w.length i • w.v i)
  rw [hu,hu,← add_sub_cancel_left (dq w u i) (u.length i • u.v i - w.length i • w.v i),
    ← h.flight hi hj] at ht
  exact ht.trans ((norm_sub_le _ _).trans_eq (add_comm _ _))

/-- Change of incidence on the same sphere. -/
theorem Agree.cosine (h : Agree w u A) (hi : i ∈ A) :
    |u.cosine i - w.cosine i| ≤ ‖dv w u i‖ + (w.radius i)⁻¹*‖dq w u i‖ := by
  have he : u.cosine i - w.cosine i =
      ⟪dv w u i,u.normal i⟫ + ⟪w.v i,u.normal i - w.normal i⟫ := by
    rw [Orbit.cosine,Orbit.cosine,dv,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [u.normal_unit,mul_one])
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [w.v_unit,one_mul,Orbit.normal,Orbit.normal,h.radius hi,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (w.radius_pos _)),dq]

/-- The velocity pairing during a flight. -/
theorem Agree.flight_pair (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    ⟪w.v i + u.v i,dq w u (i+1) - dq w u i⟫/2 = diff w u i*(1-‖dv w u i‖^2/4) := by
  rw [h.flight hi hj,add_sub_cancel_left,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,inner_add_left,inner_add_left,dv,norm_sub_sq_real,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,u.v_unit,w.v_unit,diff,
    real_inner_comm (w.v i) (u.v i)]
  ring

/-- The velocity pairing at reflection. -/
theorem Agree.turn_pair (h : Agree w u A) (hj : i+1 ∈ A) :
    ⟪w.v (i+1) + u.v (i+1) - (w.v i + u.v i),dq w u (i+1)⟫/2 =
      (u.cosine (i+1) - w.cosine (i+1)) * (w.radius (i+1))⁻¹ / 2 * ‖dq w u (i+1)‖^2 := by
  have he : w.v (i+1) + u.v (i+1) - (w.v i + u.v i) =
      (2*u.cosine (i+1)*(w.radius (i+1))⁻¹) • u.radial (i+1) -
      (-2*w.cosine (i+1)*(w.radius (i+1))⁻¹) • w.radial (i+1) := by
    rw [u.reflection,w.reflection,Orbit.normal,Orbit.normal,h.radius hj,smul_smul,smul_smul,
      neg_mul,neg_mul,neg_smul]
    abel
  have hn : ‖u.radial (i+1)‖ = ‖w.radial (i+1)‖ := by
    rw [u.radial_norm,w.radial_norm,h.radius hj]
  rw [he,dq,weighted_difference hn]
  ring

/-- Remainder. -/
theorem Agree.remainder (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    diff w u i - (pairingAt w u (i+1) - pairingAt w u i) =
      diff w u i * ‖dv w u i‖^2 / 4 -
      (u.cosine (i+1) - w.cosine (i+1)) * (w.radius (i+1))⁻¹ / 2 * ‖dq w u (i+1)‖^2 := by
  have hf := h.flight_pair hi hj
  have ht := h.turn_pair hj
  rw [inner_sub_right] at hf
  rw [inner_sub_left] at ht
  unfold pairingAt
  linarith only [hf,ht]

end Flows.Billiards3D.Section
end

/- Uniformity of the cubic remainder. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

/-- A cubic estimate uniform over all lifted balls and flights. -/
theorem cubic (T : Table) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w u : Orbit T) (A : Set ℤ) (i : ℤ) (x : ℝ),
      Agree w u A → i ∈ A → i+1 ∈ A →
      ‖dq w u i‖ + ‖dv w u i‖ ≤ x → ‖dq w u (i+1)‖ + ‖dv w u (i+1)‖ ≤ x →
      |diff w u i - (pairingAt w u (i+1) - pairingAt w u i)| ≤ K * x^3 := by
  obtain ⟨R,hr,hR⟩ := inverse_radius_bound T
  refine ⟨1+(1+R)*R,by positivity,fun w u A i x h hi hj ha hb => ?_⟩
  have hq := (le_add_of_nonneg_right (norm_nonneg _)).trans ha
  have hq' := (le_add_of_nonneg_right (norm_nonneg _)).trans hb
  have hv := (le_add_of_nonneg_left (norm_nonneg _)).trans ha
  have hv' := (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hx := (norm_nonneg _).trans hq
  have ha' := (h.time hi hj).trans (add_le_add hq hq')
  have hb' := (h.cosine hj).trans (add_le_add hv'
    (mul_le_mul (hR (w.ball (i+1)).1) hq' (norm_nonneg _) hr.le))
  have hf := mul_le_mul ha' (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (sq_nonneg _) (by positivity)
  have hc := mul_le_mul hb' (show (w.radius (i+1))⁻¹ ≤ R from hR _)
    (inv_nonneg.mpr (w.radius_pos _).le) (by positivity)
  have ht := mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2))
    (pow_le_pow_left₀ (norm_nonneg _) hq' 2) (sq_nonneg _) (by positivity)
  rw [h.remainder hi hj]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖dv w u i‖),abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_mul,abs_div,abs_mul,abs_of_pos (inv_pos.mpr (w.radius_pos (i+1))),
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg ‖dq w u (i+1)‖)]
  have hp : 0 ≤ (1+(1+R)*R)*x^3 := by positivity
  linarith only [hf,ht,hp]

end Flows.Billiards3D.Section
end

/- Summing a difference with a cubic error. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section

/-- Shifted sums and the error at the origin. -/
theorem alignment_series {f A : ℕ → ℝ} {x K r : ℝ} (hx : 0 ≤ x) (hK : 0 < K)
    (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ n, |A n| ≤ x * r^n) (hf : ∀ n, |f n| ≤ 2*x * r^n)
    (he : ∀ n, |f n - (A (n+1) - A n)| ≤ K * (x * r^n)^3) :
    Summable f ∧ (∀ n : ℕ, |∑' j, f (n+j)| ≤ (2*x * r^n) * (1-r)⁻¹) ∧
      |(∑' j, f j) + A 0| ≤ (K * x^3) * (1-r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr hr'
  have hs : Summable f := Summable.of_norm_bounded (hg.summable.mul_left (2*x))
    (fun n => by rw [Real.norm_eq_abs]; exact hf n)
  refine ⟨hs,fun n => ?_,?_⟩
  · rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hg.mul_left (2*x * r^n))
    intro j
    rw [Real.norm_eq_abs]
    exact (hf _).trans_eq (by rw [pow_add]; ring)
  let e (n : ℕ) := f n - (A (n+1) - A n)
  have hb (n : ℕ) : ‖e n‖ ≤ K * x^3 * r^n := by
    rw [Real.norm_eq_abs]
    refine (he n).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (pow_nonneg hr n) (pow_le_one₀ hr hr'.le) (by decide))
      (by positivity)
  have ht : Summable e := Summable.of_norm_bounded (hg.summable.mul_left (K*x^3)) hb
  have hA : Tendsto A atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (ha n)) ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul x
  have h₁ := (hs.hasSum.sub ht.hasSum).tendsto_sum_nat
  have hs' (n : ℕ) : ∑ i ∈ Finset.range n, (f i - e i) = A n - A 0 := by
    simpa only [e,sub_sub_cancel] using Finset.sum_range_sub A n
  simp only [hs'] at h₁
  have heq := tendsto_nhds_unique h₁ (hA.sub_const (A 0))
  rw [show (∑' j, f j) + A 0 = ∑' j, e j by linarith only [heq],← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hg.mul_left (K*x^3)) hb

end Flows.Billiards3D.Section
end

/- Removing the incidence weights in both directions. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {β d C lam : ℝ}

/-- Incidence bound on one of the half itineraries. -/
def Cosines (w u : Orbit T) (A : Set ℤ) (β d : ℝ) : Prop :=
  ∀ i ∈ A, d * exp (-β*|(i:ℝ)|) ≤ w.cosine i + u.cosine i

/-- Decay with an exponentially small incidence weight. -/
theorem remove_weight {x y z t : ℝ} (hd : 0 < d) (hβ : β ≤ lam) (ht : 0 ≤ t)
    (hx : 0 ≤ x)
    (hy : d*exp (-β*t) ≤ y) (hw : √y*x ≤ z*exp (-lam*t)) :
    x ≤ (√d)⁻¹ * z * exp (-(lam/2)*t) := by
  have hs : √d * exp (-(lam/2)*t) ≤ √y := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt ((by positivity : 0 ≤ d*exp (-β*t)).trans hy),
      mul_pow,sq_sqrt hd.le,sq,← exp_add]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hβ ht])) hd.le).trans hy
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √d * exp (-(lam/2)*t))).mp
  refine ((mul_le_mul_of_nonneg_right hs hx).trans hw).trans_eq ?_
  have he : exp (-lam*t) = exp (-(lam/2)*t)^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  rw [he]
  have hp := sqrt_pos.mpr hd
  field_simp

/-- Contraction relative to the initial displacement. -/
theorem PairRates.relative (h : PairRates T C lam) (hd : 0 < d) (hβ : β ≤ lam) :
    ∃ J : ℝ, 0 < J ∧ ∀ w u : Orbit T,
      (Agree w u (Ici 0) → Cosines w u (Ici 0) β d → ∀ n : ℕ,
        ‖dq w u n‖ + ‖dv w u n‖ ≤ J * ‖dq w u 0‖ * exp (-(lam/2)*n)) ∧
      (Agree w u (Iic 0) → Cosines w u (Iic 0) β d → ∀ n : ℕ,
        ‖dq w u (-(n:ℤ))‖ + ‖dv w u (-(n:ℤ))‖ ≤ J * ‖dq w u 0‖ * exp (-(lam/2)*n)) := by
  have hc := zero_lt_one.trans_le h.one
  have hr := h.positive
  let B := (√d)⁻¹ * C
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B+C+C*B,by positivity,fun w u => ⟨?_,?_⟩⟩
  · intro ha he n
    have hw := h.right w u 0 n (by omega) (Or.inl ha)
    have hs := he n (by simp)
    simp only [Int.cast_natCast,Int.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      at hw hs
    have hq := remove_weight (z := C * ‖dq w u 0‖) hd hβ (Nat.cast_nonneg n) (norm_nonneg (dq w u n))
      hs
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hw.trans_eq (mul_right_comm _ _ _)))
    have hv := (le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).trans hw
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -lam*n ≤ -(lam/2)*n by
        linarith only [mul_nonneg hr.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])) hc.le)
      (norm_nonneg (dq w u 0))
    have hp : 0 ≤ C*B * ‖dq w u 0‖ * exp (-(lam/2)*n) := by positivity
    unfold B at *
    linarith only [hq,hv,hh,hp]
  intro ha he n
  let i := -(n:ℤ)
  have hs := he i (by simp [i])
  have hw := (h.left w u (i-1) (-1) (by unfold i; omega) (Or.inl (by simpa))).2.2
  have hv := (h.left w u (i-1) (i-1) le_rfl
    (Or.inl (ha.mono (Iic_subset_Iic.mpr (by unfold i; omega))))).2.1
  rw [sub_add_cancel] at hv
  rw [sub_add_cancel,neg_add_cancel,show ((-1:ℤ):ℝ)-↑(i-1) = n by
    unfold i; push_cast; ring] at hw
  rw [show |(i:ℝ)| = n by simp [i]] at hs
  have hq := remove_weight (z := C * ‖dq w u 0‖) hd hβ (Nat.cast_nonneg n) (norm_nonneg (dq w u i))
    hs
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hw.trans_eq (mul_right_comm _ _ _)))
  have hp : 0 ≤ C * ‖dq w u 0‖ * exp (-(lam/2)*n) := by positivity
  change ‖dq w u i‖ + ‖dv w u i‖ ≤ _
  unfold B
  linarith only [hq,hv,mul_le_mul_of_nonneg_left hq hc.le,hp]

end Flows.Billiards3D.Section
end

/- Both orientations use positive indices for the series. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T}

/-- Bounds for an oriented half itinerary.
The function f gives the signed flight differences in order away
from collision zero. The sign is negative toward the past. -/
def Aligned (w u : Orbit T) (j : ℕ → ℤ) (f : ℕ → ℝ) (lam C : ℝ) : Prop :=
  Summable f ∧
    (∀ n : ℕ, ‖dq w u (j n)‖ + ‖dv w u (j n)‖ + |∑' i, f (n+i)| ≤
      C * exp (-(lam/2)*n) * ‖dq w u 0‖) ∧
    |(∑' n, f n) + pairingAt w u 0| ≤ C * ‖dq w u 0‖^3

/-- Common constants for the two alignment series. -/
theorem alignment_bound {lam J K : ℝ} (hl : 0 < lam) (hJ : 0 < J) (hK : 0 < K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w u : Orbit T) (j : ℕ → ℤ) (f : ℕ → ℝ), j 0 = 0 →
      (∀ n : ℕ, ‖dq w u (j n)‖ + ‖dv w u (j n)‖ ≤
        J * ‖dq w u 0‖ * exp (-(lam/2)*n)) →
      (∀ n : ℕ, |f n| ≤ ‖dq w u (j n)‖ + ‖dq w u (j (n+1))‖) →
      (∀ n : ℕ, ∀ x : ℝ, ‖dq w u (j n)‖ + ‖dv w u (j n)‖ ≤ x →
        ‖dq w u (j (n+1))‖ + ‖dv w u (j (n+1))‖ ≤ x →
        |f n - (pairingAt w u (j (n+1)) - pairingAt w u (j n))| ≤ K*x^3) →
      Aligned w u j f lam B := by
  let r := exp (-(lam/2))
  have hp : 0 < r := exp_pos _
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith only [hl])
  let B := max 1 (max (J+2*J*(1-r)⁻¹) (K*J^3*(1-r)⁻¹))
  have h₁ : J+2*J*(1-r)⁻¹ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : K*J^3*(1-r)⁻¹ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,le_max_left _ _,fun w u j f h₀ hb hf he => ?_⟩
  let x := J * ‖dq w u 0‖
  have hx : 0 ≤ x := by unfold x; positivity
  have hn (n : ℕ) : exp (-(lam/2)*n) = r^n := by
    unfold r
    rw [← exp_nat_mul,mul_comm]
  have hd (n : ℕ) : ‖dq w u (j n)‖ + ‖dv w u (j n)‖ ≤ x*r^n :=
    by rw [← hn]; exact hb n
  have hu (n : ℕ) : ‖dq w u (j (n+1))‖ + ‖dv w u (j (n+1))‖ ≤ x*r^n := by
    refine (hd (n+1)).trans ?_
    rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hr.le
  have ha (n : ℕ) : |pairingAt w u (j n)| ≤ x*r^n :=
    (pairingAt_bound _ _ _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (hd n))
  have ht (n : ℕ) : |f n| ≤ 2*x*r^n := by
    linarith only [hf n,hd n,hu n,norm_nonneg (dv w u (j n)),norm_nonneg (dv w u (j (n+1)))]
  obtain ⟨hs,hs',he'⟩ := alignment_series hx hK hp.le hr ha ht
    (fun n => he n _ (hd n) (hu n))
  refine ⟨hs,fun n => ?_,?_⟩
  · rw [hn]
    refine (add_le_add (hd n) (hs' n)).trans ?_
    exact le_trans (le_of_eq (by unfold x; ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.le n))
        (norm_nonneg (dq w u 0)))
  rw [h₀] at he'
  exact he'.trans (le_trans (le_of_eq (by unfold x; ring))
    (mul_le_mul_of_nonneg_right h₂ (by positivity)))

end Flows.Billiards3D.Section
end

/- Application to the actual signed sums of flight lengths. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {C lam β d : ℝ}

/-- For Lemma 19.3. Alignment times and their third order expansions.
Both rates and both prefactors are uniform over the pair of trajectories. -/
structure Alignment (T : Table) (lam β d B : ℝ) : Prop where
  one : 1 ≤ B
  future : ∀ w u : Orbit T, Agree w u (Ici 0) → Cosines w u (Ici 0) β d →
    Summable (fun n : ℕ => diff w u n) ∧
    (∀ n : ℕ, ‖dq w u n‖ + ‖dv w u n‖ + |forward w u n| ≤
      B * exp (-(lam/2)*n) * ‖dq w u 0‖) ∧
    |forward w u 0 + pairingAt w u 0| ≤ B * ‖dq w u 0‖^3
  past : ∀ w u : Orbit T, Agree w u (Iic 0) → Cosines w u (Iic 0) β d →
    Summable (fun n : ℕ => diff w u (-(n:ℤ)-1)) ∧
    (∀ n : ℕ, ‖dq w u (-(n:ℤ))‖ + ‖dv w u (-(n:ℤ))‖ + |backward w u n| ≤
      B * exp (-(lam/2)*n) * ‖dq w u 0‖) ∧
    |backward w u 0 + pairingAt w u 0| ≤ B * ‖dq w u 0‖^3

/-- Alignment in both time directions.
The common prefactor depends on the table and incidence lower factor. -/
theorem PairRates.alignment (h : PairRates T C lam) (hd : 0 < d) :
    ∃ B : ℝ, ∀ β ≤ lam, Alignment T lam β d B := by
  obtain ⟨K,hK,hc⟩ := cubic T
  obtain ⟨J,hJ,hb⟩ := h.relative hd le_rfl
  obtain ⟨B,hB,ht⟩ := alignment_bound (T := T) h.positive hJ hK
  refine ⟨B,fun β hβ => ?_⟩
  have hw {w u : Orbit T} {A : Set ℤ} (ha : Cosines w u A β d) : Cosines w u A lam d := by
    intro i hi
    exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (abs_nonneg _))) hd.le) (ha i hi)
  refine ⟨hB,fun w u ha hs => ?_,fun w u ha hs => ?_⟩
  · have hu := ht w u (fun n => n) (fun n => diff w u n) rfl ((hb w u).1 ha (hw hs))
    have h₁ (n : ℕ) : |diff w u n| ≤ ‖dq w u n‖ + ‖dq w u ↑(n+1)‖ := by
      rw [Nat.cast_add,Nat.cast_one]
      exact ha.time (by simp) (by rw [mem_Ici]; omega)
    have h₂ (n : ℕ) := hc w u (Ici 0) n
    obtain ⟨hsum,hbound,herr⟩ := hu h₁ (fun n x h₁' h₂' => by
      rw [Nat.cast_add,Nat.cast_one] at h₂' ⊢
      exact h₂ n x ha (by simp) (by rw [mem_Ici]; omega) h₁' h₂')
    refine ⟨hsum,fun n => ?_,?_⟩
    · simpa only [forward,Nat.cast_add] using hbound n
    simpa only [forward,Nat.cast_zero,zero_add] using herr
  let j (n : ℕ) : ℤ := -(n:ℤ)
  have hu := ht w u j (fun n => -diff w u (j n-1)) (by simp [j])
    ((hb w u).2 ha (hw hs))
  have hj (n : ℕ) : j (n+1) = j n-1 := by unfold j; omega
  have hi (n : ℕ) : j n-1 ∈ Iic (0:ℤ) := by rw [mem_Iic]; unfold j; omega
  have hi' (n : ℕ) : j n-1+1 ∈ Iic (0:ℤ) := by rw [mem_Iic]; unfold j; omega
  have h₁ (n : ℕ) : |-diff w u (j n-1)| ≤ ‖dq w u (j n)‖ + ‖dq w u (j (n+1))‖ := by
    rw [abs_neg,hj,add_comm]
    simpa only [sub_add_cancel] using ha.time (hi n) (hi' n)
  obtain ⟨hsum,hbound,herr⟩ := hu h₁ (fun n x h₁' h₂' => by
    rw [hj] at h₂' ⊢
    have hs' := hc w u _ _ x ha (hi n) (hi' n) h₂' (by rw [sub_add_cancel]; exact h₁')
    rw [sub_add_cancel] at hs'
    rw [show -diff w u (j n-1) - (pairingAt w u (j n-1) - pairingAt w u (j n)) =
      -(diff w u (j n-1) - (pairingAt w u (j n) - pairingAt w u (j n-1))) by ring,abs_neg]
    exact hs')
  refine ⟨?_,fun n => ?_,?_⟩
  · simpa only [j,neg_neg] using hsum.neg
  · simpa only [backward,j,Nat.cast_add,neg_add,sub_eq_add_neg,tsum_neg] using hbound n
  simpa only [backward,j,Nat.cast_zero,neg_zero,zero_sub,tsum_neg] using herr

end Flows.Billiards3D.Section
end
