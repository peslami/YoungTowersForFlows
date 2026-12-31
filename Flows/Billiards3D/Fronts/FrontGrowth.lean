import Flows.Billiards3D.Fronts.FrontExtend

/-! # Growth and physical clocks at the prescribed collision -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {w : WParams} {C θ : ℝ} {g n : ℕ}

/-- Admissible starting front.
The curvature condition is separate from the ancestry. -/
def Starts (T : Table) (P : Params) (ℓ : StdPair) :=
  (P.IsInitialPairOf T ℓ ∧ T.IsReady P.toTableConst ℓ.toStdGraph) ∨ T.IsPair P ℓ

/-- Both initial and inherited fronts admit a first cut. -/
theorem Starts.pre {ℓ : StdPair} (h : Starts T P ℓ) : T.IsPre P ℓ := by
  rcases h with ⟨hi,hr⟩|he
  · exact ⟨hi.isStdPairOf,ℓ,0,hi,hr,.refl⟩
  exact he.isPre

/-- For Lemma 22.3. Timed growth.
The coefficients bound respectively the duration, the total weighted
boundary, and inverse contraction in position. -/
def Growth (T : Table) (P : Params) (A B K : ℝ) : Prop :=
  ∀ ℓ, Starts T P ℓ → ∀ n : ℕ, 1 ≤ n → ∃ (H : Coll) (s : H.ι → ℝ),
    P.IsGenFamily H ∧ (∀ j, T.IsPair P (H.pair j)) ∧ Spread T ℓ H s ∧
    (∀ j, s j ∈ Icc 0 (A*(n+1 : ℝ)) ∧ Move T P ℓ (H.pair j) n (s j) (K*P.νs P.a^n)) ∧
    H.bdry ≤ ENNReal.ofReal (B*(1+ℓ.bdry))

/-- Uniform weighted boundary.
The first stopped family has an additive boundary cost, and the
evolution estimate adds at most one further constant. -/
theorem boundary_evolution {ℓ : StdPair} {k : ℕ} {D : ℝ} {F : ℕ → Coll}
    (he : T.Evolution P w k D F) (h : P.IsGenStdPair ℓ)
    (hb : (F 0).W w ≤ ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (n : ℕ) :
    (F n).bdry ≤ ENNReal.ofReal ((1+w.Λ+g*C+D*P.δ⁻¹)*(1+ℓ.bdry)) := by
  have hh := he.W_le 0 n
  rw [zero_add] at hh
  have hq : ENNReal.ofReal ((1/2:ℝ)^(n/k)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  refine ((he.family n).bdry_le_W w).1.trans (hh.trans ?_)
  refine (add_le_add_left ((mul_le_of_le_one_left' hq).trans hb) _).trans ?_
  have hδ := P.δ_pos
  have hy := w.one_add_Λ_pos
  have hz := h.bdry_nonneg
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg g),
    ← ENNReal.ofReal_add (w.pairW_nonneg h) (by positivity),
    ← ENNReal.ofReal_add (add_nonneg (w.pairW_nonneg h) (by positivity)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [w.pairW_le h,hy,mul_nonneg
    (show 0 ≤ (g:ℝ)*C+D*P.δ⁻¹ by positivity) hz]

set_option maxHeartbeats 720000 in
/-- From a uniform step estimate to growth at every collision.
Use the same cuts for the initial step sequence and for the subsequent
evolution. Their durations are summed on each final label. -/
theorem growth_of_steps (ha : T.Adm P) (hθ : θ ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C)
    (hw : T.StepPre P w θ (C * P.δ⁻¹)) :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧ Growth T P A B K := by
  obtain ⟨L,c⟩ := charts ha
  obtain ⟨g,hg⟩ := exists_nat_ge (P.τmax / P.sf)
  have hg' := (div_le_iff₀ P.sf_pos).mp hg
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hθ.2
  have hk' := (pow_le_pow_of_le_one hθ.1.le hθ.2.le k.le_succ).trans hk.le
  let D := g * C / (1 - θ) + 1
  have hδ := P.δ_pos
  have hτ := P.τmax_pos
  have hd : 0 < D := by unfold D; have := sub_pos.mpr hθ.2; positivity
  have hl := zero_lt_one.trans_le c.one
  have hK := zero_lt_one.trans_le P.one_le_Kf
  have hν := P.νs_pos P.a_pos
  have hΛ := w.one_add_Λ_pos
  refine ⟨(g+1:ℝ)*P.τmax,1+w.Λ+g*(C*P.δ⁻¹)+D*P.δ⁻¹,2*L*P.Kf/P.νs P.a,
    by positivity,by positivity,by positivity,fun ℓ h n hn => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨G,t,hG,hp,hs,hm,hb⟩ := first_collision ha hθ.2.le hw g ℓ h.pre
    (fun _ hx => (ha.const.flight _ (h.pre.mem_Omega ha hx)).2.trans hg')
  obtain ⟨F,rfl,he⟩ := ha.exists_evolution hθ hc hw.stepW hk' hg' hG hp
  obtain ⟨S⟩ := returns ha he r
  refine ⟨F r,_,he.family r,he.pairs r,hs.extend ha hG hp (he.family r) S,fun j => ?_,
    boundary_evolution he h.pre.std.toIsGenStdPair hb (by positivity) hd.le r⟩
  have h' := Move.trans ha (hm (S.parent j)).2 (S.move c hp j) zero_le_one
  rw [one_mul,add_comm 1] at h'
  refine ⟨⟨h'.descent.time_nonneg,?_⟩,?_⟩
  · push_cast
    linarith only [(hm (S.parent j)).1,(S.duration j).2,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) (Nat.cast_nonneg (α:=ℝ) r)) hτ.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) hτ.le,hτ]
  rw [pow_succ,show 2*L*P.Kf/P.νs P.a * (P.νs P.a ^ r * P.νs P.a) =
    2*L*P.Kf * P.νs P.a ^ r by field_simp]
  exact h'

/-- Growth for all sufficiently small graph radii.
All constants precede the choice of the starting front and collision count. -/
theorem growth (T : Table) (P₀ : Params) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧ Growth T P A B K := by
  obtain ⟨w,θ,C,hθ,hC,h⟩ := exists_stepPre T P₀.toTableConst P₀.a_pos
  obtain ⟨δ,hδ,hs⟩ := h P₀ rfl rfl
  exact ⟨δ,hδ,fun P hp hr ha => growth_of_steps ha hθ hC (hs P hp hr ha)⟩

end Flows.Billiards3D.Front
