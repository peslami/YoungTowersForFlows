import Flows.Billiards3D.Exchange.Segment

/-! # Put two regular trajectories in a common lift -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {w u : Orbit T} {A : Set ℤ} {r : ℝ}

/-- Translation of a bilateral orbit and a lifted ball. -/
def translate (w : Orbit T) (v : Fin 3 → ℤ) : Orbit T where
  col i := tshift v (w.col i)
  outgoing i := Table.mem_MPos_tshift.mpr (w.outgoing i)
  hit i := by rw [Table.HasCol,Table.colSet_tshift]; exact w.hit i
  clear i := Table.noTang_tshift.mpr (w.clear i)
  step i := by rw [Table.F_tshift,w.step]

/-- Move. -/
def move (v : Fin 3 → ℤ) (k : Polygon.Label T) : Polygon.Label T := (k.1,k.2+v)

/-- Translate ball. -/
theorem translate_ball (w : Orbit T) (v : Fin 3 → ℤ) (i : ℤ) :
    (w.translate v).ball i = move v (w.ball i) := by
  apply Table.obstacle_unique ((w.translate v).sphere i)
  change ‖(w.col i).1 + lattice v - T.ctr (w.ball i).1 ((w.ball i).2+v)‖ =
    T.radius (w.ball i).1
  rw [Table.tshift_sub_ctr]
  exact w.sphere i

/-- Translate agree. -/
theorem translate_agree (w : Orbit T) (v : Fin 3 → ℤ) (A : Set ℤ) :
    Agree w (w.translate v) A :=
  agree_iff.mpr ⟨v,fun i _ => by rw [translate_ball]; exact ⟨rfl,rfl⟩⟩

/-- Translated. -/
theorem translated (h : Agree w u A) :
    ∃ v, ∀ i ∈ A, (w.translate v).ball i = u.ball i := by
  obtain ⟨v,hv⟩ := agree_iff.mp h
  exact ⟨v,fun i hi => by
    rw [translate_ball]
    exact Prod.ext (hv i hi).1.symm (hv i hi).2.symm⟩

/-- Translate shift. -/
theorem translate_shift (w : Orbit T) (v : Fin 3 → ℤ) (i : ℤ) :
    (w.translate v).shift i = (w.shift i).translate v := rfl

/-- Translate radial. -/
theorem translate_radial (w : Orbit T) (v : Fin 3 → ℤ) (i : ℤ) :
    (w.translate v).radial i = w.radial i := by
  rw [radial,translate_ball]
  exact Table.tshift_sub_ctr v _ _ _

/-- Translate far. -/
theorem translate_far (v : Fin 3 → ℤ) {i : ℤ} (h : w.Far i r) : (w.translate v).Far i r := by
  intro k h₁ h₂ s hs
  let y : Polygon.Label T := (k.1,k.2-v)
  have hk : move v y = k := by simp [move,y]
  rw [translate_ball] at h₁ h₂
  have ha : y ≠ w.ball i := fun he => h₁ (hk.symm.trans (congrArg (move v) he))
  have hb : y ≠ w.ball (i+1) := fun he => h₂ (hk.symm.trans (congrArg (move v) he))
  change s ∈ Icc 0 (T.tau1 (tshift v (w.col i))) at hs
  rw [Table.tau1_tshift] at hs
  rw [← hk]
  change T.radius y.1+r ≤ ‖(flow0 s (tshift v (w.col i))).1 - T.ctr y.1 (y.2+v)‖
  rw [Table.flow0_tshift]
  change T.radius y.1+r ≤ ‖(flow0 s (w.col i)).1 + lattice v - T.ctr y.1 (y.2+v)‖
  rw [Table.tshift_sub_ctr]
  exact h y ha hb s hs

/-- Clearance is invariant under one common translation. -/
theorem translate_clearance (v : Fin 3 → ℤ) (h : w.Clearance r) : (w.translate v).Clearance r := by
  refine ⟨h.1,?_,translate_far v h.2.2.1,translate_far v h.2.2.2⟩
  change r ≤ ⟪w.v 0,(w.translate v).radial 0⟫ / T.radius ((w.translate v).ball 0).1
  rw [translate_radial,translate_ball]
  exact h.2.1

/-- Translate protected. -/
theorem translate_protected {β e : ℝ} (v : Fin 3 → ℤ) (h : Polygon.Protected w β e) :
    Polygon.Protected (w.translate v) β e := by
  intro i
  rw [translate_shift]
  exact translate_clearance v (h i)

variable {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- Translate point. -/
theorem translate_point (w : Orbit T) (hT : T.FiniteHorizon) (S : Projection T M)
    (v : Fin 3 → ℤ) (i : ℤ) : (w.translate v).point S i = w.point S i := by
  have ha := (translate_agree w v univ).projected (mem_univ i) hT S
  have hv : dv w (w.translate v) i = 0 := sub_self _
  rw [dq,translate_radial,sub_self,hv,norm_zero,add_zero,mul_zero] at ha
  exact (dist_le_zero.mp ha).symm

end Flows.Billiards3D.Section.Orbit
end

/- Compare the lifted center separation and section distance. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {p : States} {N : Option ℕ} {β e t : ℝ}

/-- Central size in the given lifts and the section point of a segment. -/
def size (w u : Orbit T) := ‖dq w u 0‖ + ‖dv w u 0‖

/-- Center. -/
def center (S : Projection T M) (p : States) := S.project (T.flow (offset T) (p 0))

/-- Size pos. -/
theorem size_pos (w u : Orbit T) : 0 ≤ size w u := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Size q. -/
theorem size_q (hc : w.ball 0 = u.ball 0) : ‖w.q 0 - u.q 0‖ ≤ size w u := by
  rw [size,norm_sub_rev,dq,Orbit.radial,Orbit.radial,hc,sub_sub_sub_cancel_right]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- Size v. -/
theorem size_v (w u : Orbit T) : ‖w.v 0 - u.v 0‖ ≤ size w u := by
  rw [size,norm_sub_rev]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- Size translate. -/
theorem size_translate (w u : Orbit T) (v : Fin 3 → ℤ) : size (w.translate v) u = size w u := by
  rw [size,size,dq,dq,Orbit.translate_radial]
  rfl

/-- Size bound. -/
theorem size_bound (hT : T.FiniteHorizon) (S : Projection T M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w u : Orbit T),
      size w u ≤ B * dist (w.point S 0) (u.point S 0) := by
  obtain ⟨K,hk,h⟩ := projected_lower (M := M) hT
  refine ⟨K+1,by linarith only [hk],fun w u => ?_⟩
  rw [size,add_mul,one_mul]
  refine add_le_add (h S w u 0) ?_
  rw [dist_comm,Orbit.point,Orbit.point,S.metric _ (u.in_model hT 0) _ (w.in_model hT 0)]
  exact le_ciInf fun a => by rw [shifted_distance hT]; exact le_max_right _ _

/-- On model. -/
theorem on_model (hT : T.FiniteHorizon) {a : E3 × E3} (h : a ∈ T.MPos) :
    T.flow (offset T) a ∈ T.config ×ˢ Metric.sphere (0 : E3) 1 := by
  have h₀ : T.flow (offset T) a ∈ T.Sigma (offset T) := ⟨a,Table.MPos_subset_M h,rfl⟩
  have ho := Table.sigma_subset_Omega (offset_pos hT).le h₀
  exact ⟨ho.1,by rw [Metric.mem_sphere,dist_zero_right]; exact ho.2.1⟩

/-- The projected displacement of a finite or bilateral segment. -/
theorem Near.bound (h : Near p w t) (hT : T.FiniteHorizon) (S : Projection T M) (hp : p 0 ∈ T.MPos) :
    dist (center S p) (w.point S 0) ≤ (1+offset T)*t := by
  rw [center,Orbit.point,S.metric _ (on_model hT hp) _ (w.in_model hT 0)]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ 0).trans ?_
  rw [(offset_separation hT).flow_eq (offset_lt hT) (Table.MPos_subset_M hp),w.shifted hT,
    Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  change max ‖(p 0).1 + offset T • (p 0).2 - (w.q 0 + offset T • w.v 0 + lattice 0)‖
    ‖(p 0).2 - w.v 0‖ ≤ _
  rw [lattice_zero,add_zero,add_sub_add_comm,← smul_sub,add_mul,one_mul]
  have ha := offset_pos hT
  refine max_le ((norm_add_le _ _).trans ?_) (h.2.trans (le_add_of_nonneg_right
    (mul_nonneg ha.le ((norm_nonneg _).trans h.1))))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 ha.le)

/-- Small word. -/
theorem small_word {C lam H : ℝ} (hp : PairRates T C lam) (hh : 1 ≤ H)
    (he : 0 < e) (β : ℝ) :
    ∃ n : ℕ, ∀ w u : Orbit T, Agree w u (Icc (-(n:ℤ)) n) →
      H * size w u * (1+exp β) ≤ e/2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-lam)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.positive))
  have hg : Tendsto (fun n : ℕ => H * (C * (exp (-lam*n) + exp (-lam*n))) * (1+exp β))
      atTop (𝓝 0) := by
    simp only [mul_comm (-lam),exp_nat_mul]
    simpa only [zero_add,mul_zero,zero_mul] using
      (((ht.add ht).const_mul C).const_mul H).mul_const (1+exp β)
  obtain ⟨n,hn⟩ := (hg.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨n,fun w u ha => ?_⟩
  have hx := hp.interval _ _ _ 0 _ (by omega) (by omega) ha
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast,zero_sub,neg_neg,sub_zero] at hx
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hh)) (by positivity)) (le_of_lt hn)

end Flows.Billiards3D.Section.Polygon
end

/- Finite and bilateral crossings on the periodic section. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {p : States} {N : Option ℕ} {β e t : ℝ}

/-- Exchange of the past on the canonical section.
A single translation aligns the entire common word. The radius may be
any positive integer or infinite, denoted by the absent radius. -/
def Exchange (S : Projection T M) (β e : ℝ) : Prop :=
  ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ w u : Orbit T,
    Protected w β e → Protected u β e → Agree w u (Icc (-(n:ℤ)) n) →
    ∃ a : Fin 3 → ℤ, (∀ i ∈ Icc (-(n:ℤ)) (n:ℤ), (w.translate a).ball i = u.ball i) ∧
      ∀ N : Option ℕ, Interior N 0 →
      ∃ p : States, Crossed N (w.translate a) u p ∧
        (∀ q : States, Crossed N (w.translate a) u q → EqOn p q {i | Inside N i}) ∧
        (∀ i, Interior N i → Cleared T (splice (w.translate a) u) p i (e/2*scale β i)) ∧
        dist (center S p) (w.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) ∧
        dist (center S p) (u.point S 0) ≤ D * dist (w.point S 0) (u.point S 0)

/-- The alignment at the joining ball fixes the translation. -/
theorem translation_unique {a b : Fin 3 → ℤ}
    (ha : (w.translate a).ball 0 = u.ball 0)
    (hb : (w.translate b).ball 0 = u.ball 0) : a = b := by
  rw [Orbit.translate_ball] at ha hb
  exact add_left_cancel (congrArg Prod.snd (ha.trans hb.symm))

/-- Exchange for all radii using the same agreement length and bound. -/
theorem exchange (S : Projection T M) (hT : T.FiniteHorizon) (d : Control T)
    {C lam : ℝ} (hp : PairRates T C lam) (hβ : 0 < β)
    (hρ : 3*β ≤ rate d) (he : 0 < e) : Exchange S β e := by
  obtain ⟨H,hH,hc⟩ := crossing d hβ hρ he
  obtain ⟨n,hn⟩ := small_word hp hH he β
  obtain ⟨B,hB,hb⟩ := size_bound hT S
  have ht := offset_pos hT
  have hh := zero_lt_one.trans_le hH
  have hk := zero_lt_one.trans_le hB
  refine ⟨n,(1+offset T)*H*B,by positivity,fun w u hw hu ha => ?_⟩
  obtain ⟨a,ha'⟩ := Orbit.translated ha
  have hz := ha' 0 (by simp)
  refine ⟨a,ha',fun N hm => ?_⟩
  have hs := hn w u ha
  rw [← size_translate w u a] at hs
  obtain ⟨p,hp,h₁,h₂,hg⟩ := hc N _ _ _ hm (Orbit.translate_protected a hw)
    hu hz (size_q hz) (size_v _ _) hs
  have h₀ := hp.outgoing 0 hm.inside
  have h₁' := h₁.bound hT S h₀
  have h₂' := h₂.bound hT S h₀
  rw [w.translate_point hT S,size_translate] at h₁'
  rw [size_translate] at h₂'
  have hu' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb w u) hh.le) (by positivity : 0 ≤ 1+offset T)
  rw [← mul_assoc,← mul_assoc,← mul_assoc] at hu'
  rw [← mul_assoc] at h₁' h₂'
  exact ⟨p,hp,fun _ hq => hp.unique hq hT,hg,h₁'.trans hu',h₂'.trans hu'⟩

/-- Finite horizon and the table incidence property fix a common exponent. -/
theorem exchange_of_incidence (S : Projection T M) (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∀ e : ℝ, 0 < e → Exchange S β e := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT hc
  obtain ⟨C,lam,hp⟩ := pair_rates_of_incidence hT hc
  exact ⟨rate d/3,div_pos (rate_pos d) (by norm_num),fun _ h₁ h₂ _ he =>
    exchange S hT d hp h₁ (by linarith only [h₂]) he⟩

end Flows.Billiards3D.Section.Polygon
end

/- the exchange lemma and Orbit form of the bilateral exchange. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {w u v : Orbit T} {β e : ℝ}

/-- Literal agreement. -/
theorem literal_agreement {A : Set ℤ} (h : ∀ i ∈ A, w.ball i = u.ball i) :
    Agree w u A := agree_iff.mpr ⟨0,fun i hi => by rw [h i hi,add_zero]; exact ⟨rfl,rfl⟩⟩

/-- Halves. -/
theorem Crossed.halves (h : Crossed none w u v.col) :
    Agree w v (Iic 0) ∧ Agree u v (Ici 0) := by
  have hb := h.toSegment.word
  exact ⟨literal_agreement (fun i hi => by rw [hb,splice_left w u hi]),
    literal_agreement (fun i hi => by rw [hb,splice_right h.common hi])⟩

/-- Uniqueness on the section after joining periodic half words. -/
theorem unique_section (hT : T.FiniteHorizon) (S : Projection T M) {y : Orbit T}
    (hp : Agree w v (Iic 0)) (hf : Agree u v (Ici 0))
    (hp' : Agree w y (Iic 0)) (hf' : Agree u y (Ici 0)) :
    ∃ a, (∀ i, y.col i = tshift a (v.col i)) ∧ ∀ i, y.point S i = v.point S i := by
  have h : Agree v y univ :=
    ((hp.symm.trans hp').union (hf.symm.trans hf') ⟨0,by simp⟩).mono
      (fun i _ => le_total i 0)
  obtain ⟨a,ha⟩ := h.unique hT
  refine ⟨a,ha,fun i => ?_⟩
  rw [← v.translate_point hT S a i]
  change S.project (T.flow (offset T) (y.col i)) =
    S.project (T.flow (offset T) (tshift a (v.col i)))
  rw [ha]

/-- Bilateral crossing as a regular trajectory of the original table. -/
theorem Exchange.bilateral (h : Exchange S β e) :
    ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ w u : Orbit T,
      Protected w β e → Protected u β e → Agree w u (Icc (-(n:ℤ)) n) →
      ∃ v : Orbit T, Agree w v (Iic 0) ∧ Agree u v (Ici 0) ∧ Protected v β (e/2) ∧
        dist (v.point S 0) (w.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) ∧
        dist (v.point S 0) (u.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) := by
  obtain ⟨n,D,hD,h⟩ := h
  refine ⟨n,D,hD,fun w u hw hu ha => ?_⟩
  obtain ⟨a,_,hh⟩ := h w u hw hu ha
  obtain ⟨p,hp,_,hc,h₁,h₂⟩ := hh none (fun _ he => by cases he)
  obtain ⟨v,rfl⟩ := hp.toSegment.bilateral
  obtain ⟨hl,hr⟩ := hp.halves
  exact ⟨v,(w.translate_agree a _).trans hl,hr,Protected.of_segment hp.toSegment hc,h₁,h₂⟩

/-- Closure under crossing for every sufficiently long central word.
The threshold and displacement bound are fixed before choosing the central word. -/
theorem Exchange.inQ {n₀ : ℕ} (h : Exchange S β (exp (-β*(n₀+1)))) (hb : 0 ≤ β) :
    ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ N : ℕ, n ≤ N → 2*n₀ ≤ N →
      ∀ z w u : Orbit T, w.InQ z β n₀ N → u.InQ z β n₀ N →
      ∃ v : Orbit T, v.InQ z β n₀ N ∧ Agree w v (Iic 0) ∧ Agree u v (Ici 0) ∧
        dist (v.point S 0) (w.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) ∧
        dist (v.point S 0) (u.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) := by
  obtain ⟨n,D,hD,hh⟩ := h.bilateral
  refine ⟨n,D,hD,fun N hn hN z w u hw hu => ?_⟩
  have ha := (hw.1.trans hu.1.symm).mono
    (Icc_subset_Icc (by omega : -(N:ℤ) ≤ -(n:ℤ)) (by omega : (n:ℤ) ≤ N))
  obtain ⟨v,hl,hr,_,h₁,h₂⟩ := hh w u (hw.2.clearance hb) (hu.2.clearance hb) ha
  exact ⟨v,hw.cross hu hb hN hl hr,hl,hr,h₁,h₂⟩

end Flows.Billiards3D.Section.Polygon
end
