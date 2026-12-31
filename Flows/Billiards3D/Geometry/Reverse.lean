import Flows.Billiards3D.Geometry.Slope

/-! # The reversed point sources at future collisions -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A B : Set ℤ}

/-- Backward. -/
theorem Orbit.backward (z : Orbit T) (i : ℤ) :
    T.HasCol (T.star (z.col (-i))) ∧
    T.tau1 (T.star (z.col (-i))) = z.length (-i-1) ∧
    T.F (T.star (z.col (-i))) = T.star (z.col (-(i+1))) := by
  have h := Table.F_star_F (z.outgoing (-i-1)) (z.hit _)
  rw [z.step,sub_add_cancel] at h
  rw [show -(i+1) = -i-1 by omega]
  exact h

/-- Reversing a regular orbit.
The zeroth point is the same collision point. The zeroth outgoing
velocity becomes the negative of the old incoming velocity. -/
def Orbit.rev (z : Orbit T) : Orbit T where
  col i := T.star (z.col (-i))
  outgoing i := Table.star_mem_MPos (z.outgoing _)
  hit i := (z.backward i).1
  clear i := by
    have h := Table.noTang_star_F (z.outgoing (-i-1)) (z.hit _) (z.clear _)
    rwa [z.step,sub_add_cancel] at h
  step i := (z.backward i).2.2

/-- Rev rev. -/
theorem Orbit.rev_rev (z : Orbit T) : z.rev.rev = z := by
  have inj : Function.Injective (@Orbit.col T) := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h
    cases h
    rfl
  apply inj
  funext i
  change T.star (T.star (z.col (- -i))) = _
  rw [neg_neg,Table.star_star (Table.MPos_subset_M (z.outgoing i))]

/-- Length rev. -/
theorem Orbit.length_rev (z : Orbit T) (i : ℤ) :
    z.rev.length i = z.length (-i-1) := (z.backward i).2.1

/-- Ball rev. -/
theorem Orbit.ball_rev (z : Orbit T) (i : ℤ) :
    z.rev.ball i = z.ball (-i) :=
  Table.obstacle_unique (z.rev.sphere i) (z.sphere (-i))

/-- V rev. -/
theorem Orbit.v_rev (z : Orbit T) (i : ℤ) :
    z.rev.v i = -z.v (-i-1) := by
  have h := Table.star_F (z.hit (-i-1))
  rw [z.step,sub_add_cancel] at h
  exact congrArg Prod.snd h

/-- Radial rev. -/
theorem Orbit.radial_rev (z : Orbit T) (i : ℤ) :
    z.rev.radial i = z.radial (-i) := by
  rw [Orbit.radial,z.ball_rev]
  rfl

/-- Cosine rev. -/
theorem Orbit.cosine_rev (z : Orbit T) (i : ℤ) :
    z.rev.cosine i = z.cosine (-i) := by
  have hn : z.rev.normal i = z.normal (-i) := by
    rw [Orbit.normal,z.radial_rev,Orbit.radius,z.ball_rev]
    rfl
  rw [Orbit.cosine,hn,z.v_rev,inner_neg_left]
  have hh := z.incoming_cosine (-i-1)
  rw [sub_add_cancel] at hh
  rw [hh,neg_neg]

/-- Dq rev. -/
theorem dq_rev (z w : Orbit T) (i : ℤ) : dq z.rev w.rev i = dq z w (-i) := by
  rw [dq,z.radial_rev,w.radial_rev,dq]

/-- Dv rev. -/
theorem dv_rev (z w : Orbit T) (i : ℤ) : dv z.rev w.rev i = -dv z w (-i-1) := by
  rw [dv,z.v_rev,w.v_rev,dv,neg_sub_neg,neg_sub]

/-- Rev. -/
theorem Agree.rev (h : Agree w u A) (hs : ∀ i ∈ B, -i ∈ A) : Agree w.rev u.rev B := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun i hi => ha (-i) (hs i hi)⟩

/-- Rev. -/
theorem Curvature.Slow.rev {β e : ℝ} (h : Curvature.Slow z β e) :
    Curvature.Slow z.rev β e := by
  intro i
  rw [z.cosine_rev]
  simpa only [Int.cast_neg,abs_neg] using h (-i)

end Flows.Billiards3D.Section
end

/- Finite and infinite point sources on the future side. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {i : ℤ} {A B : Set ℤ}

/-- Future source and stable limit.
The source distance in collisions is n+1. At a future source use
the negative incoming operator along the reversed orbit. -/
def future (z : Orbit T) (i : ℤ) (n : ℕ) := -K z.rev (-i) n
/-- Before. -/
def before (z : Orbit T) (i : ℤ) : Op := limUnder atTop (K z i)
/-- Stable. -/
def stable (z : Orbit T) (i : ℤ) := -before z.rev (-i)

/-- Tendsto before. -/
theorem tendsto_before (d : Control T) (z : Orbit T) (i : ℤ) :
    Tendsto (K z i) atTop (𝓝 (before z i)) := by
  have h : CauchySeq (K z i) := by
    apply cauchySeq_of_le_geometric (factor d) (2*d.δ⁻¹) (factor_lt d)
    intro j
    rw [dist_eq_norm]
    exact K_compare d z i (Nat.le_succ j)
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete h
  rwa [before,hA.limUnder_eq]

/-- Tendsto stable. -/
theorem tendsto_stable (d : Control T) (z : Orbit T) (i : ℤ) :
    Tendsto (future z i) atTop (𝓝 (stable z i)) :=
  (tendsto_before d z.rev (-i)).neg

/-- Separation for finite sources. -/
theorem separation (hT : T.FiniteHorizon) (d : Control T)
    (z : Orbit T) (i : ℤ) (n m : ℕ) (x : E3) :
    (bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,(-future z i m) x⟫ ∧
    ⟪x,(-future z i m) x⟫ ≤ (4*offset T)⁻¹ * ‖x‖^2 ∧
    2*(bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,(out z i n - future z i m) x⟫ := by
  rw [future,neg_neg,sub_neg_eq_add,add_apply,inner_add_right]
  obtain ⟨h₁,h₂⟩ := K_bound d hT z.rev (-i) m x
  have hh : (bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,out z i n x⟫ := by
    rw [← div_eq_inv_mul,div_le_iff₀' (bound_pos d)]
    exact (K_lower d z i n).reflection z i (bound_pos d).le x
  exact ⟨h₁,h₂,by linarith only [h₁,hh]⟩

/-- Point limit. -/
theorem point_limit {f : ℕ → Op} {U : Op} (h : Tendsto f atTop (𝓝 U)) (x : E3) :
    Tendsto (fun n => ⟪x,f n x⟫) atTop (𝓝 ⟪x,U x⟫) := by
  have hh : Continuous (fun X : Op => ⟪x,X x⟫) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  exact (hh.tendsto U).comp h

/-- The stable and unstable operators remain separated. -/
theorem separation_limit (hT : T.FiniteHorizon) (d : Control T)
    (z : Orbit T) (i : ℤ) (x : E3) :
    (bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,(-stable z i) x⟫ ∧
    ⟪x,(-stable z i) x⟫ ≤ (4*offset T)⁻¹ * ‖x‖^2 ∧
    2*(bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,(unstable z i - stable z i) x⟫ := by
  have h := tendsto_stable d z i
  have ha := point_limit h.neg x
  have hb := point_limit ((tendsto_unstable d z i).sub h) x
  exact ⟨ge_of_tendsto' ha (fun m => (separation hT d z i 0 m x).1),
    le_of_tendsto' ha (fun m => (separation hT d z i 0 m x).2.1),
    ge_of_tendsto' hb (fun m => (separation hT d z i m m x).2.2)⟩

end Flows.Billiards3D.Section.Curvature
end

/- Pull the common past estimate through the central
reflection in reverse time. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {d : Control T} {A : Set ℤ}
    {H R E e β C lam : ℝ} {m : ℕ}

/-- Transverse neg. -/
theorem transverse_neg (v x : E3) : transverse (-v) x = transverse v x := by
  rw [transverse,inner_neg_left,neg_smul,smul_neg,neg_neg,transverse]

/-- Reverse arrival. -/
theorem reverse_arrival (z w u : Orbit T) :
    ‖arriving z.rev w.rev u.rev (-1) (before z.rev 0)‖ =
    ‖dv w u 0 - stable z 0 (transverse (z.v 0) (dq w u 0))‖ := by
  rw [arriving,dv_rev,z.v_rev,neg_add_cancel,neg_neg,sub_self,transverse_neg,
    dq_rev,neg_zero,stable,neg_zero,neg_apply,sub_neg_eq_add,sub_eq_add_neg,← neg_add,norm_neg]

/-- Limit of the reflection error at the central collision.
This direction estimates the incoming deviation by the outgoing one. -/
theorem incoming_error (h : Bounds d R) (hw : Agree z w A) (hu : Agree z u A)
    (hi : 0 ∈ A) (he : gap z w 0 ≤ E) (hf : gap z u 0 ≤ E) (hc : (z.cosine 0)⁻¹ ≤ H) :
    ‖arriving z w u (-1) (before z 0)‖ ≤
      ‖departing z w u 0 (unstable z 0)‖ + 14*R^2*H*E*gap w u 0 := by
  have h₁ : Continuous (fun X : Op => ‖arriving z w u (-1) X‖) :=
    (continuous_const.sub (continuous_id.clm_apply continuous_const)).norm
  have h₂ : Continuous (fun X : Op => ‖departing z w u 0 X‖) :=
    (continuous_const.sub (continuous_id.clm_apply continuous_const)).norm
  have ht := (h₁.tendsto _).comp (tendsto_before d z 0)
  have ht' := (h₂.tendsto _).comp (tendsto_unstable d z 0)
  refine le_of_tendsto_of_tendsto' ht (ht'.add (tendsto_const_nhds (x := 14*R^2*H*E*gap w u 0)))
    (fun n => ?_)
  have hh := turn_error (i := -1) hw hu (by simpa using hi) (h.radius _) h.one
    (by simpa using he) (by simpa using hf) (by simpa using hc) (K z 0 n)
    ((K_upper d z 0 n).trans h.short)
  rw [neg_add_cancel] at hh
  let y := rho z 0 (departing z w u 0 (out z 0 n))
  have hy : ‖y‖ = ‖departing z w u 0 (out z 0 n)‖ := reflect_isometry (z.normal_unit _) _
  change ‖arriving z w u (-1) (K z 0 n)‖ ≤ ‖departing z w u 0 (out z 0 n)‖ + _
  rw [← hy,add_comm]
  refine (norm_le_norm_sub_add _ y).trans (add_le_add_left ?_ _)
  rw [norm_sub_rev]
  exact hh

end Flows.Billiards3D.Section.Curvature
end

/- Slopes on both families with the same rate. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {d : Control T} {A : Set ℤ}
    {H R E e β C lam : ℝ} {m : ℕ}

/-- Rev interval. -/
theorem rev_interval (zw : Agree z w (Icc (-(m:ℤ)) m)) :
    Agree z.rev w.rev (Icc (-(m:ℤ)) m) := by
  exact zw.rev (fun i hi => by rw [mem_Icc] at hi ⊢; omega)

/-- Center gap. -/
theorem center_gap (hp : PairRates T C lam) (zw : Agree z w (Icc (-(m:ℤ)) m))
    (d : Control T) : gap z w 0 ≤ 2*C*exp (-slopeRate d lam*m) := by
  have ht := hp.interval z w _ 0 _ (by simp) (by simp) zw
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast,zero_sub,neg_neg,sub_zero] at ht
  have hh' := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (slopeRate_le d hp.positive)) (Nat.cast_nonneg m))
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add hh' hh')
    (zero_le_one.trans hp.one)).trans_eq (by ring))

/-- Slope estimate on a common future. -/
theorem stable_slope (d : Control T) (hp : PairRates T C lam) (he : 0 < e) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≤ slopeRate d lam, ∀ m : ℕ, ∀ z w u : Orbit T,
      Slow z β e → Slow w β e → Agree z w (Icc (-(m:ℤ)) m) →
      Agree z u (Icc (-(m:ℤ)) m) → Agree w u (Ici 0) →
      ‖dv w u 0 - stable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤
        B * exp (-slopeRate d lam*m) * ‖dq w u 0‖ := by
  obtain ⟨R,h⟩ := bounds d
  obtain ⟨B,hB,hu⟩ := unstable_slope d hp he
  obtain ⟨J,hJ,hj⟩ := hp.relative he le_rfl
  have hR := zero_lt_one.trans_le h.one
  have hc := zero_lt_one.trans_le hp.one
  refine ⟨B+28*R^2*e⁻¹*C*J,by positivity,?_⟩
  intro β hb m z w u hz hw zw zu wu
  have wr : Agree w.rev u.rev (Iic 0) := wu.rev (by simp)
  have hv := hu β hb m _ _ _ hz.rev hw.rev (rev_interval zw) (rev_interval zu) wr
  conv_rhs at hv => rw [dq_rev,neg_zero]
  have hg := (hj w.rev u.rev).2 wr
    (hw.rev.pair he (hb.trans (slopeRate_le d hp.positive)) _ _) 0
  simp only [Nat.cast_zero,neg_zero,mul_zero,exp_zero,mul_one] at hg
  have hq : gap w.rev u.rev 0 ≤ J*‖dq w u 0‖ := by
    refine hg.trans_eq ?_
    rw [dq_rev,neg_zero]
  have h0 : (z.rev.cosine 0)⁻¹ ≤ e⁻¹ :=
    inv_anti₀ he (by simpa using hz.rev 0)
  rw [← reverse_arrival]
  refine (incoming_error h (rev_interval zw) (rev_interval zu) (by simp)
    (center_gap hp (rev_interval zw) d) (center_gap hp (rev_interval zu) d) h0).trans ?_
  exact (add_le_add hv (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq (by ring)

/-- Slope estimates from uniform incidence.
The constants governing the exponent are chosen before the cosine
coefficient and the three states. -/
theorem slope (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → ∃ B : ℝ, 0 < B ∧
    ∀ β ≤ c, ∀ m : ℕ, ∀ z w u : Orbit T, Slow z β e → Slow w β e →
      Agree z w (Icc (-(m:ℤ)) m) → Agree z u (Icc (-(m:ℤ)) m) →
      (Agree w u (Iic 0) →
        ‖dv w u 0 - unstable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖) ∧
      (Agree w u (Ici 0) →
        ‖dv w u 0 - stable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖) := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT hc
  obtain ⟨C,lam,hp⟩ := pair_rates_of_incidence hT hc
  refine ⟨slopeRate d lam,slopeRate_pos d hp.positive,?_⟩
  intro e he
  obtain ⟨A,hA,ha⟩ := unstable_slope d hp he
  obtain ⟨B,hB,hb⟩ := stable_slope d hp he
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro β hβ m z w u hz hw zw zu
  exact ⟨fun h => (ha β hβ m z w u hz hw zw zu h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (exp_pos _).le) (norm_nonneg _)),
    fun h => (hb β hβ m z w u hz hw zw zu h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (exp_pos _).le) (norm_nonneg _))⟩

end Flows.Billiards3D.Section.Curvature
end
