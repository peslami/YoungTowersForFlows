import Flows.Billiards3D.Geometry.Step

/-! # Unstable operators and the accumulation of errors -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {C lam R H E G : ℝ} {d : Control T} {k : ℕ}

/-- Unstable curvature at a collision.
The restriction to the transverse plane is used throughout. -/
def unstable (z : Orbit T) (i : ℤ) : Op := limUnder atTop (out z i)

/-- Tendsto unstable. -/
theorem tendsto_unstable (d : Control T) (z : Orbit T) (i : ℤ) :
    Tendsto (out z i) atTop (𝓝 (unstable z i)) := by
  obtain ⟨U,hU⟩ := converges d z i
  rwa [unstable,hU.limUnder_eq]

/-- A common bound for the flight and reflection coefficients. -/
structure Bounds (d : Control T) (R : ℝ) : Prop where
  one : 1 ≤ R
  radius : ∀ j, (T.radius j)⁻¹ ≤ R
  flight : d.L ≤ R
  short : d.δ⁻¹ ≤ R

/-- Bounds. -/
theorem bounds (d : Control T) : ∃ R, Bounds d R := by
  obtain ⟨r,_,hr⟩ := inverse_radius_bound T
  exact ⟨max (max 1 r) (max d.L d.δ⁻¹),(le_max_left _ _).trans (le_max_left _ _),
    fun j => (hr j).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

/-- Out norm. -/
theorem out_norm (h : Bounds d R) (z : Orbit T) (i : ℤ)
    (hc : (z.cosine i)⁻¹ ≤ H) (n : ℕ) :
    ‖out z i n‖ ≤ 5*R*H := by
  have hR := zero_lt_one.trans_le h.one
  have hv := z.cosine_pos i
  have hr := z.radius_pos i
  have hh := ((one_le_inv₀ hv).mpr (z.cosine_le_one _)).trans hc
  have h₀ : (z.radius i)⁻¹ ≤ R := h.radius _
  have h₁ := reflect_norm (z.normal_unit i)
  have h₂ := ((contraction_right h₁ (rho z i * K z i n)).trans
    (contraction_left h₁ _)).trans ((K_upper d z i n).trans h.short)
  unfold out theta J
  refine (norm_add_le _ _).trans ((add_le_add h₂ (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*z.cosine i/z.radius i),
    abs_of_pos (by positivity : 0 < 2/(z.radius i*z.cosine i)),
    show ‖(1:Op)‖ = 1 from ContinuousLinearMap.norm_id,mul_one]
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ 2/(z.radius i*z.cosine i))
    (rank_norm (eta_norm z i))
  have h₄ : 2*z.cosine i/z.radius i ≤ 2*R := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (z.cosine_le_one _)) h₀
      (by positivity) (by norm_num)
  have h₅ : 2/(z.radius i*z.cosine i) ≤ 2*R*H := by
    rw [div_eq_mul_inv,mul_inv,← mul_assoc]
    gcongr
  linarith only [h₃,h₄,h₅,le_mul_of_one_le_right hR.le hh]

/-- Initial error. -/
theorem initial_error (h : Bounds d R) (hc : (z.cosine i)⁻¹ ≤ H)
    (hg : gap w u i ≤ G) (n : ℕ) :
    ‖departing z w u i (out z i n)‖ ≤ 6*R*H*G := by
  have hR := zero_lt_one.trans_le h.one
  have hh := ((one_le_inv₀ (z.cosine_pos i)).mpr (z.cosine_le_one _)).trans hc
  have hG := (gap_nonneg _ _ _).trans hg
  have h₀ := ((out z i n).le_of_opNorm_le (out_norm h z i hc n)
    (transverse (z.v i) (dq w u i))).trans (mul_le_mul_of_nonneg_left
      ((transverse.norm_le _ (z.v_unit i)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hg)) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hg) h₀).trans
    (by linarith only [le_mul_of_one_le_left hG (one_le_mul_of_one_le_of_one_le h.one hh)]))

/-- Geometric contraction with a constant forcing bound. -/
theorem contract_steps {f : ℕ → ℝ} {a b r : ℝ} (hr : 0 ≤ r) (hs : r < 1) (hb : 0 ≤ b)
    (h : f 0 ≤ a) (hj : ∀ j, j < k → f (j+1) ≤ r*f j + b) :
    f k ≤ r^k*a + b/(1-r) := by
  have hp : 0 < 1-r := by linarith
  induction k with
  | zero => simpa using h.trans (le_add_of_nonneg_right (show 0 ≤ b/(1-r) by positivity))
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left (ih (fun j hj' => hj j (by omega))) hr
    have h₂ := div_mul_cancel₀ b hp.ne'
    rw [pow_succ]
    linarith only [hj k (by omega),h₁,h₂]

end Flows.Billiards3D.Section.Curvature
end

/- Pass from every earlier source to the unstable operator. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {C lam R H E G : ℝ} {d : Control T} {k : ℕ}

set_option maxRecDepth 4096 in
/-- Accumulated deviation on an interval ending at zero.
The estimates on the separations and on incidence need only hold on
the last k steps including both ends. -/
theorem accumulated (h : Bounds d R) (hw : Agree z w A) (hu : Agree z u A)
    (hs : Icc (-(k:ℤ)) 0 ⊆ A)
    (hc : ∀ i ∈ Icc (-(k:ℤ)) 0, (z.cosine i)⁻¹ ≤ H)
    (hg : ∀ i ∈ Icc (-(k:ℤ)) 0, gap w u i ≤ G)
    (he : ∀ i ∈ Icc (-(k:ℤ)) 0, gap z w i ≤ E ∧ gap z u i ≤ E) :
    ‖departing z w u 0 (unstable z 0)‖ ≤
      factor d ^ k * (6*R*H*G) + 36*R^2*H*E*G/(1-factor d) := by
  have ht : Tendsto (fun n => ‖departing z w u 0 (out z 0 n)‖) atTop
      (𝓝 ‖departing z w u 0 (unstable z 0)‖) := by
    have hh : Continuous (fun X : Op => ‖departing z w u 0 X‖) :=
      (continuous_const.sub (continuous_id.clm_apply continuous_const)).norm
    exact (hh.tendsto _).comp (tendsto_unstable d z 0)
  have hm : -(k:ℤ) ∈ Icc (-(k:ℤ)) 0 := by simp
  have hR := zero_lt_one.trans_le h.one
  have hH := (inv_pos.mpr (z.cosine_pos _)).trans_le (hc _ hm)
  have hG := (gap_nonneg _ _ _).trans (hg _ hm)
  have hE := (gap_nonneg _ _ _).trans (he _ hm).1
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  let f (j : ℕ) := ‖departing z w u (-(k:ℤ)+j) (out z (-(k:ℤ)+j) (n-k+j))‖
  have h₀ : f 0 ≤ 6*R*H*G := by
    simpa only [f,Nat.cast_zero,add_zero] using initial_error h (hc _ hm) (hg _ hm) (n-k)
  have hf (j : ℕ) (hj : j < k) : f (j+1) ≤ factor d * f j + 36*R^2*H*E*G := by
    let i := -(k:ℤ)+j
    have hi : i ∈ Icc (-(k:ℤ)) 0 := by unfold i; rw [mem_Icc]; omega
    have hi' : i+1 ∈ Icc (-(k:ℤ)) 0 := by unfold i; rw [mem_Icc]; omega
    have hq := step_error d hw hu (hs hi) (hs hi') (he _ hi).1 (he _ hi').1 (he _ hi).2
      (he _ hi').2 h.one (h.radius _) h.flight h.short (hc _ hi') (n-k+j)
    have hj' := mul_le_mul_of_nonneg_left (add_le_add (hg _ hi) (hg _ hi'))
      (show 0 ≤ 18*R^2*H*E by positivity)
    simp only [f,Nat.cast_add,Nat.cast_one,← add_assoc]
    dsimp only [i] at hq hj'
    have hqr := hq.trans (add_le_add_right hj' _)
    rw [show 18*R^2*H*E*(G+G)=36*R^2*H*E*G by ring] at hqr
    exact hqr
  simpa only [f,neg_add_cancel,Nat.sub_add_cancel hn] using
    contract_steps (factor_pos d).le (factor_lt d) (by positivity) h₀ hf

end Flows.Billiards3D.Section.Curvature
end

/- During the last half of a long common word all the data
are exponentially close to those of the reference trajectory. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A : Set ℤ}
    {C lam R H E G β e σ : ℝ} {d : Control T} {m k : ℕ}

/-- Cosine bound along one orbit. -/
def Slow (z : Orbit T) (β e : ℝ) :=
  ∀ i : ℤ, e * exp (-β*|(i:ℝ)|) ≤ z.cosine i

/-- Pair. -/
theorem Slow.pair (h : Slow z β e) (he : 0 < e) (hb : β ≤ lam) (u : Orbit T) (A : Set ℤ) :
    Cosines z u A lam e := by
  intro i _
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) he.le).trans
    ((h i).trans (le_add_of_nonneg_right (u.cosine_pos _).le))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (abs_nonneg _)

/-- Inverse. -/
theorem Slow.inverse (h : Slow z β e) (he : 0 < e) (hb : β ≤ σ) (hs : 0 ≤ σ)
    (hi : i ∈ Icc (-(k:ℤ)) 0) : (z.cosine i)⁻¹ ≤ e⁻¹ * exp (σ*k) := by
  refine (inv_anti₀ (by positivity) (h i)).trans ?_
  rw [mul_inv,neg_mul,exp_neg,inv_inv]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hh := hi.1
  have hh' := hi.2
  have hi₀ : (i:ℝ) ≤ 0 := by exact_mod_cast hh'
  have hi₁ : -(k:ℝ) ≤ i := by exact_mod_cast hh
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos hi₀]; linarith) hs)

/-- Middle. -/
theorem middle (hp : PairRates T C lam) (hw : Agree z w (Icc (-(m:ℤ)) m))
    (hm : 2*k ≤ m) (hi : i ∈ Icc (-(k:ℤ)) 0) :
    gap z w i ≤ 2*C*exp (-lam*k) := by
  have hc := zero_lt_one.trans_le hp.one
  rw [mem_Icc] at hi
  refine (hp.interval _ _ _ _ _ (by omega) (by omega) hw).trans ?_
  have hs : -(k:ℝ) ≤ i := by exact_mod_cast hi.1
  have ht : (i:ℝ) ≤ 0 := by exact_mod_cast hi.2
  have hq : 2*(k:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : exp (-lam*((i:ℝ)-(-(m:ℤ):ℤ))) ≤ exp (-lam*k) := by
    rw [exp_le_exp,Int.cast_neg,Int.cast_natCast]
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hp.positive.le)
  have h₂ : exp (-lam*(((m:ℤ):ℝ)-i)) ≤ exp (-lam*k) := by
    rw [exp_le_exp,Int.cast_natCast]
    exact mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg k (α := ℝ)])
      (neg_nonpos.mpr hp.positive.le)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le).trans_eq (by ring)

end Flows.Billiards3D.Section.Curvature
end

/- Choosing a common rate before the incidence constant. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {C lam R H J β e σ : ℝ} {d : Control T} {m k : ℕ}

/-- Rate for the slope estimate. -/
def slopeRate (d : Control T) (lam : ℝ) := min lam (-log (factor d))/3

/-- Slope rate pos. -/
theorem slopeRate_pos (d : Control T) (h : 0 < lam) : 0 < slopeRate d lam :=
  div_pos (lt_min h (neg_pos.mpr (log_neg (factor_pos d) (factor_lt d)))) (by norm_num)

/-- Slope rate le. -/
theorem slopeRate_le (d : Control T) (h : 0 < lam) : slopeRate d lam ≤ lam := by
  unfold slopeRate
  linarith [min_le_left lam (-log (factor d))]

/-- Decay power. -/
theorem decay_power (h : 0 < σ) (hs : 3*σ ≤ lam) (hm : m ≤ 2*k+1) :
    exp (-lam*k)*exp (σ*k) ≤ exp σ*exp (-σ*m) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  have hu : (m:ℝ) ≤ 2*k+1 := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hu h.le]

/-- Grow decay. -/
theorem grow_decay {x : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (hJ : 0 < J) (he : 0 < e)
    (hc : 0 < C) (hl : 0 < lam) (hm : m ≤ 2*k+1) :
    let s := slopeRate d lam
    let a := e⁻¹ * exp (s*k)
    let G := J*x
    let E := 2*C*exp (-lam*k)
    factor d ^ k * (6*R*a*G) + 36*R^2*a*E*G/(1-factor d) ≤
      ((6*R + 72*R^2*C/(1-factor d))*e⁻¹*J*exp s)*exp (-s*m)*x := by
  intro s a G E
  have hp := slopeRate_pos d hl
  have hf : 0 < 1-factor d := sub_pos.mpr (factor_lt d)
  have hv : factor d ^ k * exp (s*k) ≤ exp s * exp (-s*m) := by
    rw [show factor d^k = exp (-(-log (factor d))*k) by
      rw [neg_neg,mul_comm,exp_nat_mul,exp_log (factor_pos d)]]
    exact decay_power hp (by unfold s slopeRate; linarith [min_le_right lam (-log (factor d))]) hm
  have hw := decay_power hp (by unfold slopeRate; linarith [min_le_left lam (-log (factor d))] :
    3*slopeRate d lam ≤ lam) hm
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 6*R*e⁻¹*J*x)
  have h₂ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 72*R^2*C*e⁻¹*J*x/(1-factor d))
  dsimp only [a,E,G,s] at *
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Flows.Billiards3D.Section.Curvature
end

/- Chords on a common past. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {C lam R H J β e σ : ℝ} {d : Control T}

/-- Slope estimate on a common past.
The coefficient can depend on the lower bound at zero. The rate and
the upper bound for the incidence exponent are fixed by the table. -/
theorem unstable_slope (d : Control T) (hp : PairRates T C lam) (he : 0 < e) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≤ slopeRate d lam, ∀ m : ℕ, ∀ z w u : Orbit T,
      Slow z β e → Slow w β e → Agree z w (Icc (-(m:ℤ)) m) →
      Agree z u (Icc (-(m:ℤ)) m) → Agree w u (Iic 0) →
      ‖dv w u 0 - unstable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤
        B * exp (-slopeRate d lam*m) * ‖dq w u 0‖ := by
  obtain ⟨R,h⟩ := bounds d
  obtain ⟨J,hJ,hj⟩ := hp.relative he le_rfl
  have hs := slopeRate_pos d hp.positive
  have hR := zero_lt_one.trans_le h.one
  have hf : 0 < 1-factor d := sub_pos.mpr (factor_lt d)
  have hc := zero_lt_one.trans_le hp.one
  refine ⟨(6*R+72*R^2*C/(1-factor d))*e⁻¹*J*exp (slopeRate d lam),by positivity,?_⟩
  intro β hb m z w u hz hw zw zu wu
  let k := m/2
  have hk : 2*k ≤ m := by unfold k; omega
  have ha : Icc (-(k:ℤ)) 0 ⊆ Icc (-(m:ℤ)) m := by
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  have hs' := hw.pair he (hb.trans (slopeRate_le d hp.positive)) u (Iic 0)
  have hg (i : ℤ) (hi : i ∈ Icc (-(k:ℤ)) 0) : gap w u i ≤ J * ‖dq w u 0‖ := by
    have hi' : (-(i.natAbs:ℤ)) = i := by rw [mem_Icc] at hi; omega
    have hh := (hj w u).2 wu hs' i.natAbs
    rw [hi'] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by have := hp.positive; positivity)) (Nat.cast_nonneg _))))
  have hh := accumulated h zw zu ha (fun _ hi => hz.inverse he hb hs.le hi) hg
    (fun _ hi => ⟨middle hp zw hk hi,middle hp zu hk hi⟩)
  exact hh.trans (grow_decay (d := d) (norm_nonneg _) hR hJ he hc hp.positive
    (by unfold k; omega : m ≤ 2*k+1))

end Flows.Billiards3D.Section.Curvature
end
