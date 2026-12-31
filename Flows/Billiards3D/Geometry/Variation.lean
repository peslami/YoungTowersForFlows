import Flows.Billiards3D.Geometry.Energy

/-! # Scalar consequences of the reflection identity -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Dv bound. -/
theorem dv_bound (w u : Orbit T) (i : ℤ) : ‖dv w u i‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [u.v_unit,w.v_unit]; norm_num)

/-- Dq bound. -/
theorem dq_bound (w u : Orbit T) {R : ℝ} (hR : ∀ j, T.radius j ≤ R) (i : ℤ) :
    ‖dq w u i‖ ≤ 2*R := by
  unfold dq
  refine (norm_sub_le _ _).trans ?_
  rw [u.radial_norm,w.radial_norm,two_mul]
  exact add_le_add (hR _) (hR _)

/-- D bound. -/
theorem D_bound (w u : Orbit T) {R : ℝ} (hR : ∀ j, T.radius j ≤ R) (i : ℤ) :
    |D w u i| ≤ 2*R*2 := by
  rw [D,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (dq_bound w u hR i) (dv_bound w u i) (norm_nonneg _)
      ((norm_nonneg _).trans (dq_bound w u hR i)))

/-- Separate lower bounds on the drop. -/
theorem Agree.losses (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    (w.length i + u.length i)/2 * ‖dv w u i‖^2 ≤ D w u i - D w u (i+1) ∧
    (w.cosine (i+1) + u.cosine (i+1)) / w.radius (i+1) * ‖dq w u (i+1)‖^2 ≤
      D w u i - D w u (i+1) := by
  rw [h.energy hi hj]
  have ha := w.length_pos i
  have hb := u.length_pos i
  have hc := w.cosine_pos (i+1)
  have hd := u.cosine_pos (i+1)
  have hr := w.radius_pos (i+1)
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

/-- Decreasing. -/
theorem Agree.decreasing (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    D w u (i+1) ≤ D w u i := by
  have ha := w.length_pos i
  have hb := u.length_pos i
  exact sub_nonneg.mp ((le_trans (by positivity)) (h.losses hi hj).1)

/-- Equal of no drop. -/
theorem Agree.equal_of_no_drop (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (he : D w u i = D w u (i+1)) : dv w u i = 0 ∧ dq w u (i+1) = 0 := by
  obtain ⟨h₁,h₂⟩ := h.losses hi hj
  rw [he,sub_self] at h₁ h₂
  have ha := w.length_pos i
  have hb := u.length_pos i
  have hc := w.cosine_pos (i+1)
  have hd := u.cosine_pos (i+1)
  have hr := w.radius_pos (i+1)
  constructor
  · by_contra hne
    exact h₁.not_gt (by positivity)
  by_contra hne
  exact h₂.not_gt (by positivity)

/-- The square of the scalar quantity is bounded by its drop. -/
theorem Agree.square (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    {R δ : ℝ} (hR : ∀ j, T.radius j ≤ R) (hδ : T.GapBound δ) :
    D w u i ^ 2 ≤ ((2*R)^2 / δ) * (D w u i - D w u (i+1)) := by
  have h₁ := hδ.le_tau1 (w.outgoing i) (w.hit i)
  have h₂ := hδ.le_tau1 (u.outgoing i) (u.hit i)
  have he : δ * ‖dv w u i‖^2 ≤ D w u i - D w u (i+1) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (h.losses hi hj).1
    unfold Orbit.length
    linarith
  calc
    _ = |D w u i|^2 := (sq_abs _).symm
    _ ≤ (2*R*‖dv w u i‖)^2 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [D,abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (dq_bound w u hR i) (norm_nonneg _))
    _ = ((2*R)^2 / δ) * (δ * ‖dv w u i‖^2) := by
      rw [← mul_assoc,div_mul_cancel₀ _ hδ.1.ne',mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (div_nonneg (sq_nonneg _) hδ.1.le)

end Flows.Billiards3D.Section
end

/- The signs on the two half itineraries. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

/-- Sign of a bounded decreasing sequence.
A negative initial value forces a fixed loss at every step. -/
theorem sign_of_drop (f : ℕ → ℝ) {K B : ℝ} (hk : 0 < K)
    (hb : ∀ n, |f n| ≤ B)
    (h : ∀ n, f n ≤ 0 → f n ^ 2 ≤ K * (f n - f (n+1))) : 0 ≤ f 0 := by
  by_contra! h₀
  let c := f 0 ^ 2 / K
  have hc : 0 < c := div_pos (sq_pos_of_ne_zero h₀.ne) hk
  have hl (n : ℕ) : f n ≤ f 0 - n*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hf : f n ≤ f 0 := ih.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hc.le))
      have hh : c ≤ f n - f (n+1) := by
        unfold c
        rw [div_le_iff₀' hk]
        apply le_trans _ (h n (hf.trans h₀.le))
        exact sq_le_sq.mpr (by rw [abs_of_neg h₀,abs_of_neg (hf.trans_lt h₀)]; linarith)
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (B/c)
  have hh := (div_lt_iff₀ hc).mp hn
  linarith [(abs_le.mp (hb n)).1,hl n]

variable {T : Table} {w u : Orbit T} {i : ℤ}

/-- Radius bound. -/
theorem radius_bound (T : Table) : ∃ R : ℝ, 0 < R ∧ ∀ j, T.radius j ≤ R := by
  obtain ⟨R,hR⟩ := (Set.finite_range T.radius).bddAbove
  exact ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun j =>
    (hR (mem_range_self j)).trans (le_max_left _ _)⟩

/-- Future and past sign inequalities. -/
theorem Agree.future_sign (h : Agree w u (Ici i)) (hT : T.FiniteHorizon) :
    0 ≤ D w u i := by
  obtain ⟨R,hr,hR⟩ := radius_bound T
  obtain ⟨δ,hδ⟩ := T.exists_gapBound hT
  have hK : 0 < (2*R)^2 / δ := div_pos (by positivity) hδ.1
  have hh := sign_of_drop (fun n => D w u (i+n)) hK (fun _ => D_bound w u hR _) (by
    intro n _
    rw [Nat.cast_succ,← add_assoc]
    exact h.square (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hR hδ)
  simpa using hh

/-- Past sign. -/
theorem Agree.past_sign (h : Agree w u (Iic i)) (hT : T.FiniteHorizon) :
    D w u i ≤ 0 := by
  obtain ⟨R,hr,hR⟩ := radius_bound T
  obtain ⟨δ,hδ⟩ := T.exists_gapBound hT
  have hK : 0 < (2*R)^2 / δ := div_pos (by positivity) hδ.1
  have hh := sign_of_drop (fun n => -D w u (i-n)) hK
    (fun _ => by rw [abs_neg]; exact D_bound w u hR _) (by
    intro n hn
    have h₁ : i-((n+1:ℕ):ℤ) ∈ Iic i := mem_Iic.mpr (by omega)
    have h₂ : i-((n+1:ℕ):ℤ)+1 ∈ Iic i := mem_Iic.mpr (by omega)
    have hs := h.square h₁ h₂ hR hδ
    have hd := h.decreasing h₁ h₂
    rw [show i-((n+1:ℕ):ℤ)+1 = i-n by omega] at hs hd
    rw [neg_sq,neg_sub_neg]
    exact (pow_le_pow_left₀ (neg_nonpos.mp hn) hd 2).trans hs)
  simpa using hh

end Flows.Billiards3D.Section
end

/- Equality of the itineraries and uniqueness in a common lift. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {i j : ℤ}

/-- Antitone. -/
theorem Agree.antitone (h : Agree w u (Icc i j)) : AntitoneOn (D w u) (Icc i j) := by
  intro a ha b hb hab
  obtain ⟨n,hn⟩ : ∃ n : ℕ, b = a+n := ⟨(b-a).toNat,by omega⟩
  subst b
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : a + n ∈ Icc i j := by simp only [mem_Icc] at *; omega
    rw [Nat.cast_succ,← add_assoc] at hb ⊢
    exact (h.decreasing hm hb).trans (ih hm (by omega))

/-- Last velocity. -/
theorem Agree.last_velocity {A : Set ℤ} (h : Agree w u A) (hi : i+1 ∈ A)
    (hv : dv w u i = 0) (hq : dq w u (i+1) = 0) : dv w u (i+1) = 0 := by
  have he : u.normal (i+1) = w.normal (i+1) := by
    unfold Orbit.normal
    rw [h.radius hi,sub_eq_zero.mp hq]
  unfold dv at *
  rw [u.incoming,w.incoming,sub_eq_zero.mp hv,he,sub_self]

/-- Finite itinerary with prescribed endpoint positions.
At least one flight is needed to determine the outgoing velocities. -/
theorem Agree.endpoints (h : Agree w u (Icc i j)) (hlt : i < j)
    (hi : dq w u i = 0) (hj : dq w u j = 0) :
    ∃ a, ∀ k ∈ Icc i j, u.col k = tshift a (w.col k) := by
  obtain ⟨a,ha⟩ := h.positions
  have h₀ : D w u i = 0 := by rw [D,hi,inner_zero_left,neg_zero]
  have h₁ : D w u j = 0 := by rw [D,hj,inner_zero_left,neg_zero]
  have he (k) (hk : k ∈ Icc i j) : D w u k = 0 :=
    le_antisymm ((h.antitone (left_mem_Icc.mpr hlt.le) hk hk.1).trans_eq h₀)
      (h₁.symm.trans_le (h.antitone hk (right_mem_Icc.mpr hlt.le) hk.2))
  have hh (k : ℤ) (hk : k ∈ Icc i j) (hl : k+1 ∈ Icc i j) :=
    h.equal_of_no_drop hk hl ((he k hk).trans (he _ hl).symm)
  refine ⟨a,fun k hk => ?_⟩
  have hn : dq w u k = 0 := by
    rcases hk.1.eq_or_lt with rfl|hl
    · exact hi
    have hp : k-1 ∈ Icc i j := by simp only [mem_Icc] at *; omega
    simpa only [sub_add_cancel] using (hh _ hp (by simpa)).2
  have hv : dv w u k = 0 := by
    rcases hk.2.eq_or_lt with rfl|hl
    · have hp : k-1 ∈ Icc i k := by simp only [mem_Icc] at *; omega
      have h' : k-1+1 ∈ Icc i k := by simpa only [sub_add_cancel] using hk
      simpa only [sub_add_cancel] using
        h.last_velocity h' (hh _ hp h').1 (hh _ hp h').2
    exact (hh k hk (by simp only [mem_Icc] at *; omega)).1
  exact Prod.ext (sub_eq_zero.mp ((ha k hk).symm.trans hn)) (sub_eq_zero.mp hv)

/-- Lemma 19.2(v) (A complete itinerary determines the orbit up to translation). -/
theorem Agree.unique (h : Agree w u univ) (hT : T.FiniteHorizon) :
    ∃ a, ∀ i, u.col i = tshift a (w.col i) := by
  obtain ⟨a,ha⟩ := h.positions
  have he (k : ℤ) : D w u k = 0 :=
    le_antisymm ((h.mono (subset_univ (Iic k))).past_sign hT)
      ((h.mono (subset_univ (Ici k))).future_sign hT)
  have hh (k : ℤ) :=
    h.equal_of_no_drop (mem_univ k) (mem_univ _) ((he k).trans (he _).symm)
  refine ⟨a,fun k => ?_⟩
  have hn : dq w u k = 0 := by simpa using (hh (k-1)).2
  exact Prod.ext (sub_eq_zero.mp ((ha k (mem_univ k)).symm.trans hn))
    (sub_eq_zero.mp (hh k).1)

end Flows.Billiards3D.Section
