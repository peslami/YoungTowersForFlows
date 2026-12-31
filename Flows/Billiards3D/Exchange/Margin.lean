import Flows.Billiards3D.Exchange.HalfDecay

/-! # The actual minimum of the cosine and the two closed-flight clearances -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {w u : Orbit T} {r : ℝ} {i : ℤ}

/-- The clearance at any collision in the original index convention. -/
theorem shifted_clearance :
    (w.shift i).Clearance r ↔ r ≤ 1 ∧ r ≤ w.cosine i ∧ w.Far (i-1) r ∧ w.Far i r := by
  have ha : (w.shift i).Far (-1) r ↔ w.Far (i-1) r :=
    ⟨Polygon.far_shift,Polygon.shift_far⟩
  have hb : (w.shift i).Far 0 r ↔ w.Far i r := by
    have hh : (w.shift i).Far 0 r ↔ w.Far (i+0) r :=
      ⟨Polygon.far_shift,Polygon.shift_far⟩
    rwa [add_zero] at hh
  rw [Clearance,ha,hb,cosine,normal,real_inner_smul_right,← div_eq_inv_mul]
  change (r ≤ 1 ∧ r ≤ ⟪w.v (i+0),w.radial (i+0)⟫ / w.radius (i+0) ∧ _) ↔ _
  rw [add_zero]

/-- Far zero. -/
theorem far_zero (w : Orbit T) (i : ℤ) : w.Far i 0 := by
  intro k _ _ s hs
  rw [add_zero]
  rcases hs.2.eq_or_lt with rfl|hl
  · change T.radius k.1 ≤ ‖w.q i + w.length i • w.v i - T.ctr k.1 k.2‖
    rw [← w.flight]
    exact Table.mem_config_iff.mp (Table.M_subset_Omega
      (Table.MPos_subset_M (w.outgoing (i+1)))).1 _ _
  have hm := Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i))
  exact Table.mem_config_iff.mp (Table.flow0_mem_Omega hm hs.1
    (fun ht => hl.not_ge ht.2)).1 _ _

/-- Clearance zero. -/
theorem clearance_zero (w : Orbit T) (i : ℤ) : (w.shift i).Clearance 0 :=
  shifted_clearance.mpr ⟨zero_le_one,(w.cosine_pos i).le,w.far_zero _,w.far_zero _⟩

/-- Joint clearance at collision i. -/
def margin (w : Orbit T) (i : ℤ) := sSup {r | (w.shift i).Clearance r}

/-- Margin le. -/
theorem margin_le {r : ℝ} (h : ∀ s, (w.shift i).Clearance s → s ≤ r) : w.margin i ≤ r :=
  csSup_le ⟨0,w.clearance_zero i⟩ (fun s hs => h s hs)

/-- The joint clearance is attained as a lower bound. -/
theorem margin_clear (w : Orbit T) (i : ℤ) : (w.shift i).Clearance (w.margin i) := by
  refine ⟨margin_le (fun _ h => h.1),margin_le (fun _ h => h.2.1),?_,?_⟩
  · intro k h₁ h₂ s hs
    exact (le_sub_iff_add_le'.mp (margin_le (fun _ h =>
      le_sub_iff_add_le'.mpr (h.2.2.1 k h₁ h₂ s hs))))
  intro k h₁ h₂ s hs
  exact (le_sub_iff_add_le'.mp (margin_le (fun _ h =>
    le_sub_iff_add_le'.mpr (h.2.2.2 k h₁ h₂ s hs))))

/-- Le margin. -/
theorem le_margin : r ≤ w.margin i ↔ (w.shift i).Clearance r := by
  refine ⟨fun h => (w.margin_clear i).mono h,fun h => ?_⟩
  exact le_csSup (show BddAbove {s | (w.shift i).Clearance s} from
    ⟨1,fun _ hs => hs.1⟩) h

/-- Margin nonneg. -/
theorem margin_nonneg (w : Orbit T) (i : ℤ) : 0 ≤ w.margin i :=
  le_margin.mpr (w.clearance_zero i)

/-- Margin one. -/
theorem margin_one (w : Orbit T) (i : ℤ) : w.margin i ≤ 1 := (w.margin_clear i).1

end Flows.Billiards3D.Section.Orbit
end

/- Transfer the two adjacent flight bounds. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {r d : ℝ} {i : ℤ} {A : Set ℤ}

/-- Equal flight fractions on two lifted lines. -/
theorem flight_near {s : ℝ} (hs : s ∈ Icc 0 1)
    (ha : ‖u.q i - w.q i‖ ≤ d) (hb : ‖u.q (i+1) - w.q (i+1)‖ ≤ d) :
    ‖(u.q i + (s*u.length i) • u.v i) - (w.q i + (s*w.length i) • w.v i)‖ ≤ d := by
  rw [Polygon.fraction (u.flight i),Polygon.fraction (w.flight i),
    add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hb hs.1)).trans_eq (by ring)

/-- Far near. -/
theorem far_near (h₁ : w.ball i = u.ball i) (h₂ : w.ball (i+1) = u.ball (i+1))
    (ha : ‖u.q i - w.q i‖ ≤ d) (hb : ‖u.q (i+1) - w.q (i+1)‖ ≤ d)
    (hf : w.Far i r) : u.Far i (r-d) := by
  intro k hk hk' s hs
  rw [← h₁] at hk
  rw [← h₂] at hk'
  let a := s/u.length i
  have hp : a ∈ Icc 0 1 := ⟨div_nonneg hs.1 (u.length_pos _).le,
    (div_le_one (u.length_pos _)).mpr hs.2⟩
  have hq := hf k hk hk' (a*w.length i) ⟨mul_nonneg hp.1 (w.length_pos _).le,
    mul_le_of_le_one_left (w.length_pos _).le hp.2⟩
  have he := flight_near hp ha hb
  rw [show a*u.length i = s by exact div_mul_cancel₀ _ (u.length_pos i).ne',norm_sub_rev] at he
  change T.radius k.1 + r ≤ ‖w.q i + (a*w.length i) • w.v i - T.ctr k.1 k.2‖ at hq
  change T.radius k.1 + (r-d) ≤ ‖u.q i + s • u.v i - T.ctr k.1 k.2‖
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (w.q i + (a*w.length i) • w.v i) (u.q i + s • u.v i) (T.ctr k.1 k.2)
  linarith only [hq,he,hh]

/-- Change of clearance under itinerary agreement up to translation. -/
theorem Agree.far (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (ha : ‖dq w u i‖ ≤ d) (hb : ‖dq w u (i+1)‖ ≤ d)
    (hf : w.Far i r) : u.Far i (r-d) := by
  obtain ⟨v,hv⟩ := Orbit.translated h
  have he : ∀ j ∈ A, dq w u j = u.q j - (w.translate v).q j := by
    intro j h₀
    rw [dq,← w.translate_radial v,Orbit.radial,Orbit.radial,hv j h₀,sub_sub_sub_cancel_right]
  rw [he i hi] at ha
  rw [he _ hj] at hb
  exact far_near (hv _ hi) (hv _ hj) ha hb (Orbit.translate_far _ hf)

/-- Sum of collision errors at three consecutive indices. -/
def deviation (w u : Orbit T) (i : ℤ) := ‖dq w u i‖ + ‖dv w u i‖

/-- Triple. -/
def triple (w u : Orbit T) (i : ℤ) :=
  deviation w u (i-1) + deviation w u i + deviation w u (i+1)

/-- Deviation symm. -/
theorem deviation_symm (w u : Orbit T) (i : ℤ) : deviation w u i = deviation u w i := by
  rw [deviation,deviation,dq,dq,dv,dv,norm_sub_rev,norm_sub_rev (u.v i)]

/-- Triple symm. -/
theorem triple_symm (w u : Orbit T) (i : ℤ) : triple w u i = triple u w i := by
  simp only [triple,deviation_symm w u]

end Flows.Billiards3D.Section
end

/- Uniform control of the joint clearance. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {r K : ℝ} {i : ℤ} {A : Set ℤ}

/-- Deviation nonneg. -/
theorem deviation_nonneg (w u : Orbit T) (i : ℤ) : 0 ≤ deviation w u i :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Deviation pos. -/
theorem deviation_pos (w u : Orbit T) (i : ℤ) : ‖dq w u i‖ ≤ deviation w u i :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- Triple nonneg. -/
theorem triple_nonneg (w u : Orbit T) (i : ℤ) : 0 ≤ triple w u i :=
  add_nonneg (add_nonneg (deviation_nonneg _ _ _) (deviation_nonneg _ _ _))
    (deviation_nonneg _ _ _)

/-- The same loss covers the cosine and both adjacent flights. -/
theorem Agree.clearance (h : Agree w u A) (h₁ : i-1 ∈ A) (h₂ : i ∈ A) (h₃ : i+1 ∈ A)
    (hk : 1 ≤ K) (hr : (w.radius i)⁻¹ ≤ K) (hc : (w.shift i).Clearance r) :
    (u.shift i).Clearance (r - K*triple w u i) := by
  obtain ⟨ha,hb,hp,hf⟩ := Orbit.shifted_clearance.mp hc
  have hs := le_mul_of_one_le_left (triple_nonneg w u i) hk
  have ht := (triple_nonneg w u i).trans hs
  have hl := deviation_nonneg w u (i-1)
  have hm := deviation_nonneg w u i
  have hu := deviation_nonneg w u (i+1)
  have hq₁ : ‖dq w u (i-1)‖ ≤ K*triple w u i := by
    refine (deviation_pos w u _).trans (le_trans ?_ hs)
    unfold triple
    linarith only [hm,hu]
  have hq₂ : deviation w u i ≤ triple w u i := by
    unfold triple
    linarith only [hl,hu]
  have hq₂' := (deviation_pos w u i).trans (hq₂.trans hs)
  have hq₃ : ‖dq w u (i+1)‖ ≤ K*triple w u i := by
    refine (deviation_pos w u _).trans (le_trans ?_ hs)
    unfold triple
    linarith only [hl,hm]
  refine Orbit.shifted_clearance.mpr ⟨(sub_le_self r ht).trans ha,?_,?_,h.far h₂ h₃ hq₂' hq₃ hf⟩
  · have hh := (abs_le.mp (h.cosine h₂)).1
    have hx := mul_le_mul_of_nonneg_left hq₂ (zero_le_one.trans hk)
    unfold deviation at hx
    linarith only [hb,hh,hx,mul_le_mul_of_nonneg_right hr (norm_nonneg (dq w u i)),
      le_mul_of_one_le_left (norm_nonneg (dv w u i)) hk]
  exact h.far (i := i-1) (d := K*triple w u i) h₁ (by rw [sub_add_cancel]; exact h₂)
    hq₁ (by rw [sub_add_cancel]; exact hq₂') hp

/-- Clearance with the three local errors.
The labels may differ by a common lattice translation. -/
theorem margin_lipschitz (T : Table) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (w u : Orbit T) (i : ℤ),
      Agree w u (Icc (i-1) (i+1)) →
      |w.margin i - u.margin i| ≤ K*triple w u i := by
  obtain ⟨R,hR,h⟩ := inverse_radius_bound T
  let K := max 1 R
  have hk : 1 ≤ K := le_max_left _ _
  have hr (w : Orbit T) (j : ℤ) : (w.radius j)⁻¹ ≤ K :=
    (h _).trans (le_max_right _ _)
  refine ⟨K,hk,fun w u i ha => ?_⟩
  have h₁ : i-1 ∈ Icc (i-1) (i+1) := by rw [mem_Icc]; omega
  have h₂ : i ∈ Icc (i-1) (i+1) := by rw [mem_Icc]; omega
  have h₃ : i+1 ∈ Icc (i-1) (i+1) := by rw [mem_Icc]; omega
  have hp := Orbit.le_margin.mpr (ha.clearance h₁ h₂ h₃ hk (hr _ _) (w.margin_clear i))
  have hf := Orbit.le_margin.mpr (ha.symm.clearance h₁ h₂ h₃ hk (hr _ _) (u.margin_clear i))
  rw [triple_symm] at hf
  rw [abs_le]
  constructor <;> linarith only [hp,hf]

end Flows.Billiards3D.Section
end

/- Whole cylinders defined by a single orbit of small clearance. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {C lam β K : ℝ} {i : ℤ} {n : ℕ}

/-- Local inside. -/
theorem local_inside (hn : 1 ≤ n) (hi : i ∈ Icc (-1) 1) : i ∈ Icc (-(n:ℤ)) (n:ℤ) := by
  rw [mem_Icc] at hi ⊢
  omega

/-- Local error. -/
theorem PairRates.local_error (hp : PairRates T C lam) (hn : 1 ≤ n)
    (ha : Agree w u (Icc (-(n:ℤ)) n)) (hi : i ∈ Icc (-1) 1) :
    deviation w u i ≤ 2*C*exp lam*exp (-lam*n) := by
  have hx := local_inside hn hi
  have hh := hp.interval w u _ i _ hx.1 hx.2 ha
  simp only [Int.cast_neg,Int.cast_natCast] at hh
  have hl : -(1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi.1
  have hr : (i:ℝ) ≤ 1 := by exact_mod_cast hi.2
  have h₁ : exp (-lam*((i:ℝ) - -(n:ℝ))) ≤ exp lam*exp (-lam*n) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hl hp.positive.le]
  have h₂ : exp (-lam*((n:ℝ) - i)) ≤ exp lam*exp (-lam*n) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hr hp.positive.le]
  exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (zero_le_one.trans hp.one)).trans_eq
    (by ring))

/-- Three. -/
theorem PairRates.three (hp : PairRates T C lam) (hn : 1 ≤ n)
    (ha : Agree w u (Icc (-(n:ℤ)) n)) :
    triple w u 0 ≤ 6*C*exp lam*exp (-lam*n) := by
  unfold triple
  linarith only [hp.local_error hn ha (show (0:ℤ)-1 ∈ Icc (-1) 1 by decide),
    hp.local_error hn ha (show (0:ℤ) ∈ Icc (-1) 1 by decide),
    hp.local_error hn ha (show (0:ℤ)+1 ∈ Icc (-1) 1 by decide)]

/-- Eventually smaller. -/
theorem eventually_smaller (h : β < lam) (A : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A*exp (-lam*n) ≤ exp (-β*n) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(lam-β))).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr h)))
  have hu : Tendsto (fun n : ℕ => A * exp (-(lam-β)*n)) atTop (𝓝 0) := by
    simp only [mul_comm (-(lam-β)),exp_nat_mul]
    simpa only [mul_zero] using ht.const_mul A
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨N,fun n hn => ?_⟩
  have hh := mul_le_mul_of_nonneg_right (le_of_lt (hN n hn)) (exp_pos (-β*n)).le
  rw [one_mul,mul_assoc,← exp_add,show -(lam-β)*(n:ℝ) + -β*n = -lam*n by ring] at hh
  exact hh

/-- A whole bad cylinder lies in the doubled clearance sublevel set.
The exponent may be any positive number below the pair rate. -/
theorem PairRates.bad (hp : PairRates T C lam) (hb : β < lam) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ w : Orbit T,
      ¬w.Pass β n → ¬w.Clearance (2*exp (-β*n)) := by
  obtain ⟨K,hK,h⟩ := margin_lipschitz T
  obtain ⟨N,hN⟩ := eventually_smaller hb (K*(6*C*exp lam))
  refine ⟨max 1 N,le_max_left _ _,fun n hn w hw hc => ?_⟩
  have hl := (le_max_left _ _).trans hn
  have hr := (le_max_right _ _).trans hn
  apply hw
  intro u ha
  have hloc : Agree w u (Icc ((0:ℤ)-1) (0+1)) := ha.mono (fun _ hi =>
    local_inside hl (by simpa using hi))
  have hm := (h w u 0 hloc).trans (mul_le_mul_of_nonneg_left (hp.three hl ha) (zero_le_one.trans hK))
  rw [← mul_assoc K] at hm
  have hs := (abs_le.mp (hm.trans (hN _ hr))).2
  have he : 2*exp (-β*n) ≤ w.margin 0 := Orbit.le_margin.mpr (by rwa [Orbit.shift_zero])
  rw [← u.shift_zero]
  exact Orbit.le_margin.mp (by linarith only [hs,he] : exp (-β*n) ≤ u.margin 0)

/-- The enlarged sublevel set used in the visit estimate. -/
theorem PairRates.bad_three (hp : PairRates T C lam) (hβ : 0 < β) (hb : β < lam/2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ w : Orbit T,
      ¬w.Pass β n → ¬w.Clearance (3*exp (-β*n)) := by
  obtain ⟨N,hN,h⟩ := hp.bad (by linarith only [hβ,hb] : β < lam)
  exact ⟨N,hN,fun n hn w hw hc => h n hn w hw
    (hc.mono (by linarith only [exp_pos (-β*n)]))⟩

end Flows.Billiards3D.Section
end
