import Flows.Billiards3D.Exchange.Bounce

/-! # Actual collision states on the prescribed index set -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {z : Word T} {x : Positions}
    {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- A finite regular segment or a bilateral regular trajectory.
The terminal state is outgoing. Only flights within the index interval are required. -/
abbrev States := ℤ → E3 × E3

/-- Segment. -/
structure Segment (N : Option ℕ) (T : Table) (z : Word T) (p : States) : Prop where
  sphere : ∀ i, Inside N i → ‖(p i).1 - T.ctr (z i).1 (z i).2‖ = T.radius (z i).1
  outgoing : ∀ i, Inside N i → p i ∈ T.MPos
  hit : ∀ i, Leg N i → T.HasCol (p i)
  clear : ∀ i, Leg N i → T.NoTang (p i)
  step : ∀ i, Leg N i → T.F (p i) = p (i+1)

/-- Clearance on the adjacent flights of a regular segment. -/
def Away (T : Table) (z : Word T) (p : States) (i : ℤ) (r : ℝ) : Prop :=
  ∀ k : Label T, k ≠ z i → k ≠ z (i+1) → ∀ s ∈ Icc 0 (T.tau1 (p i)),
    T.radius k.1 + r ≤ ‖(flow0 s (p i)).1 - T.ctr k.1 k.2‖

/-- Cleared. -/
def Cleared (T : Table) (z : Word T) (p : States) (i : ℤ) (r : ℝ) : Prop :=
  r ≤ 1 ∧ r ≤ ⟪(p i).2,T.nrm (p i).1⟫ ∧ Away T z p (i-1) r ∧ Away T z p i r

open Classical in
/-- The minimizing polygon as collision states.
At a finite terminal index the collision map supplies the reflected velocity. -/
def states (T : Table) (N : Option ℕ) (x : Positions) : States :=
  fun i => if Leg N i then state x i else T.F (state x (i-1))

/-- States eq. -/
theorem states_eq (T : Table) (x : Positions) (hi : Leg N i) : states T N x i = state x i := by
  simp only [states,ite_eq_left hi]

/-- States last. -/
theorem states_last (T : Table) (x : Positions) (hi : ¬Leg N i) :
    states T N x i = T.F (state x (i-1)) := by simp only [states,ite_eq_right hi]

/-- Last leg. -/
theorem last_leg (hm : Interior N 0) (hi : Inside N i) (hl : ¬Leg N i) :
    Leg N (i-1) := by
  have hp : 0 ≤ i := by
    by_contra! hn
    apply hl
    refine ⟨hi,fun n he => ?_⟩
    have := hi n he
    omega
  refine ⟨fun n he => ?_,by rw [sub_add_cancel]; exact hi⟩
  have := hi n he
  have := hm n he
  omega

/-- Inner vertex. -/
theorem inner_vertex (hi : Leg N i) (hj : Leg N (i+1)) : Interior N (i+1) := by
  intro n he
  have hl := hi.1 n he
  have hr := hj.2 n he
  omega

/-- Terminal. -/
theorem Transverse.terminal (h : Transverse T z x (i-1)) :
    (T.F (state x (i-1))).1 = x i := by rw [h.map,sub_add_cancel]

/-- Post. -/
theorem Transverse.post (h : Transverse T z x i) : T.F (state x i) ∈ T.MPos :=
  Table.post_mem_MPos h.hit (velocity_unit h.pos)

/-- Position. -/
theorem position (hm : Interior N 0) (h : ∀ j, Leg N j → Transverse T z x j)
    (hi : Inside N i) : (states T N x i).1 = x i := by
  by_cases h₁ : Leg N i
  · rw [states_eq _ _ h₁]
    rfl
  rw [states_last _ _ h₁]
  exact (h _ (last_leg hm hi h₁)).terminal

/-- Regular flights join with the actual collision map. -/
theorem segment (hm : Interior N 0) (h : ∀ j, Leg N j → Transverse T z x j)
    (hb : ∀ j, Interior N j → ∃ r, Bounce T z x j r) : Segment N T z (states T N x) := by
  constructor
  · intro i hi
    rw [position hm h hi]
    by_cases hl : Leg N i
    · exact (h i hl).start
    simpa only [sub_add_cancel] using (h _ (last_leg hm hi hl)).finish
  · intro i hi
    by_cases hl : Leg N i
    · rw [states_eq _ _ hl]
      exact (h i hl).outgoing
    rw [states_last _ _ hl]
    exact (h _ (last_leg hm hi hl)).post
  · intro i hi
    rw [states_eq _ _ hi]
    exact (h i hi).hit
  · intro i hi
    rw [states_eq _ _ hi]
    exact (h i hi).clear
  intro i hi
  rw [states_eq _ _ hi]
  by_cases hl : Leg N (i+1)
  · rw [states_eq _ _ hl,(h i hi).map]
    obtain ⟨_,hr⟩ := hb _ (inner_vertex hi hl)
    have he := hr.reflect
    rw [add_sub_cancel_right] at he
    exact Prod.ext rfl he.symm
  rw [states_last _ _ hl,add_sub_cancel_right]

end Flows.Billiards3D.Section.Polygon
end

/- Preserve the exact clearance at every interior collision. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {z : Word T} {x : Positions}
    {N : Option ℕ} {i : ℤ} {e t β : ℝ} {p : States}

/-- Away. -/
theorem Transverse.away (h : Transverse T z x i) (hi : Leg N i) {r : ℝ} (hf : Far T z x i r) :
    Away T z (states T N x) i r := by
  intro k h₁ h₂ s hs
  rw [states_eq _ _ hi,h.time] at hs
  rw [states_eq _ _ hi]
  exact hf k h₁ h₂ s hs

/-- The crossing conditions in a common lattice lift. -/
structure Crossed (N : Option ℕ) (w u : Orbit T) (p : States) : Prop
    extends Segment N T (splice w u) p where
  middle : Interior N 0
  common : w.ball 0 = u.ball 0
  ends : ∀ n : ℕ, N = some n →
    (p (-(n:ℤ))).1 = w.q (-(n:ℤ)) ∧ (p n).1 = u.q n

/-- Crossed. -/
theorem Follow.crossed (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) : Crossed N w u (states T N x) := by
  have ht := fun j (hj : Leg N j) => h.transverse hw hu hb he hs hj
  refine ⟨segment h.middle ht (fun j hj => ⟨_,h.bounce hw hu hb he hs hj⟩),
    h.middle,h.common,fun n hn => ?_⟩
  have h₁ : Inside N (-(n:ℤ)) := by
    intro m hm
    have := Option.some.inj (hn.symm.trans hm)
    omega
  have h₂ : Inside N n := by
    intro m hm
    have := Option.some.inj (hn.symm.trans hm)
    omega
  rw [position h.middle ht h₁,position h.middle ht h₂]
  exact h.ends n hn

/-- Half clearance on the exact closed adjacent flights. -/
theorem Follow.cleared (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) (hi : Interior N i) :
    Cleared T (splice w u) (states T N x) i (e/2*scale β i) := by
  have hl := (h.far hw hu hb hs hi.left).2
  rw [sub_add_cancel] at hl
  refine ⟨?_,?_,(h.transverse hw hu hb he hs hi.left).away hi.left hl,
    (h.transverse hw hu hb he hs hi.right).away hi.right (h.far hw hu hb hs hi.right).1⟩
  · exact (mul_le_mul_of_nonneg_right (half_le_self he.le) (scale_pos _ _).le).trans (hw i).1
  rw [states_eq _ _ hi.right]
  exact (h.bounce hw hu hb he hs hi).out

/-- Bilateral. -/
theorem Segment.bilateral (h : Segment none T z p) : ∃ v : Orbit T, v.col = p := by
  have hi (j : ℤ) : Inside none j := fun _ he => by cases he
  have hl (j : ℤ) : Leg none j := ⟨hi _,hi _⟩
  exact ⟨⟨p,fun i => h.outgoing i (hi i),fun i => h.hit i (hl i),
    fun i => h.clear i (hl i),fun i => h.step i (hl i)⟩,rfl⟩

/-- Word. -/
theorem Segment.word {v : Orbit T} (h : Segment none T z v.col) : v.ball = z := by
  funext i
  exact Table.obstacle_unique (v.sphere i) (h.sphere i (fun _ he => by cases he))

end Flows.Billiards3D.Section.Polygon
end

/- Express the clearance using the shifted regular orbit. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {v : Orbit T} {z : Word T} {i : ℤ} {r : ℝ}

/-- Shift far. -/
theorem shift_far {j k : ℤ} (h : v.Far (j+k) r) : (v.shift j).Far k r := by
  intro y hy hy' s hs
  refine h y hy ?_ s hs
  rw [add_assoc]
  exact hy'

/-- Clearance. -/
theorem Segment.clearance (h : Segment none T z v.col)
    (hc : Cleared T z v.col i r) : (v.shift i).Clearance r := by
  rw [← h.word] at hc
  refine ⟨hc.1,?_,shift_far ?_,shift_far ?_⟩
  · change r ≤ ⟪v.v (i+0),v.radial (i+0)⟫ / v.radius (i+0)
    rw [add_zero,div_eq_inv_mul,← real_inner_smul_right]
    have ht := hc.2.1
    change r ≤ ⟪v.v i,T.nrm (v.q i)⟫ at ht
    rw [contact_normal] at ht
    exact ht
  · exact hc.2.2.1
  rw [add_zero]
  exact hc.2.2.2

/-- Of segment. -/
theorem Protected.of_segment (h : Segment none T z v.col) {β : ℝ}
    (hc : ∀ i, Interior none i → Cleared T z v.col i (r*scale β i)) :
    Protected v β r := fun i => h.clearance (hc i (fun _ he => by cases he))

end Flows.Billiards3D.Section.Polygon
end

/-! Finite uniqueness without extending either trajectory. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {z : Word T} {p q : States} {N : Option ℕ} {i : ℤ}

/-- Position. -/
theorem Segment.position (h : Segment N T z p) (hi : Leg N i) :
    (p (i+1)).1 = (p i).1 + T.tau1 (p i) • (p i).2 := by
  rw [← h.step i hi,Table.F_eq (h.hit i hi)]

/-- Positive radial change of outgoing velocity on a finite segment. -/
theorem Segment.kick (h : Segment N T z p) (hi : Leg N i) :
    ∃ c : ℝ, 0 < c ∧ (p (i+1)).2 = (p i).2 +
      c • ((p (i+1)).1 - T.ctr (z (i+1)).1 (z (i+1)).2) := by
  have hm := h.step i hi
  rw [Table.F_eq (h.hit i hi),← h.position hi] at hm
  have hv := congrArg Prod.snd hm.symm
  simp only at hv
  have hc := (Table.mem_MPos_iff.mp (h.outgoing _ hi.2)).2
  have hs := h.sphere _ hi.2
  have hh : ⟪(p i).2,T.nrm (p (i+1)).1⟫ = -⟪(p (i+1)).2,T.nrm (p (i+1)).1⟫ := by
    rw [hv,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,Table.norm_nrm hs]
    ring
  refine ⟨2*⟪(p (i+1)).2,T.nrm (p (i+1)).1⟫ * (T.radius (z (i+1)).1)⁻¹,
    mul_pos (mul_pos zero_lt_two hc) (inv_pos.mpr (T.radius_pos _)),?_⟩
  rw [hh,mul_neg,neg_smul,sub_neg_eq_add] at hv
  rw [mul_smul,← Table.nrm_eq hs]
  exact hv

/-- The scalar comparison for arbitrary finite collision segments. -/
def score (p q : States) (i : ℤ) :=
  -⟪(p i).1 - (q i).1,(p i).2 - (q i).2⟫

/-- Jump sign. -/
theorem Segment.jump_sign (hp : Segment N T z p) (hq : Segment N T z q) (hi : Leg N i) :
    0 ≤ ⟪(p (i+1)).1-(q (i+1)).1,
      ((p (i+1)).2-(q (i+1)).2) - ((p i).2-(q i).2)⟫ := by
  obtain ⟨a,ha,h₁⟩ := hp.kick hi
  obtain ⟨b,hb,h₂⟩ := hq.kick hi
  have ht := weighted_difference ((hp.sphere _ hi.2).trans (hq.sphere _ hi.2).symm) a b
  rw [sub_sub_sub_cancel_right] at ht
  rw [h₁,h₂,add_sub_add_comm,add_sub_cancel_left,real_inner_comm,ht]
  positivity

/-- Loss of the scalar for genuine flights inside the finite word. -/
theorem Segment.loss (hp : Segment N T z p) (hq : Segment N T z q) (hi : Leg N i) :
    (T.tau1 (p i) + T.tau1 (q i))/2 * ‖(p i).2-(q i).2‖^2 ≤ score p q i - score p q (i+1) := by
  have hh := hp.jump_sign hq hi
  have hp' := (hp.outgoing i hi.1).1
  have hq' := (hq.outgoing i hi.1).1
  have ht := weighted_difference (hp'.trans hq'.symm) (T.tau1 (p i)) (T.tau1 (q i))
  have he : (p (i+1)).1 - (q (i+1)).1 - ((p i).1-(q i).1) =
      T.tau1 (p i) • (p i).2 - T.tau1 (q i) • (q i).2 := by
    rw [hp.position hi,hq.position hi,add_sub_add_comm,add_sub_cancel_left]
  rw [← he,inner_sub_left] at ht
  rw [inner_sub_right] at hh
  unfold score
  linarith only [hh,ht]

end Flows.Billiards3D.Section.Polygon
end

/- Uniqueness inside the requested interval. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {z : Word T} {p q : States} {N : Option ℕ} {i j : ℤ} {w u : Orbit T}

/-- Decrease. -/
theorem Segment.decrease (hp : Segment N T z p) (hq : Segment N T z q) (hi : Leg N i) :
    score p q (i+1) ≤ score p q i := by
  have h₁ := Table.tau1_pos (hp.hit i hi)
  have h₂ := Table.tau1_pos (hq.hit i hi)
  exact sub_nonneg.mp (le_trans (by positivity) (hp.loss hq hi))

/-- Antitone. -/
theorem Segment.antitone (hp : Segment N T z p) (hq : Segment N T z q)
    (hi : Inside N i) (hj : Inside N j) (hij : i ≤ j) : score p q j ≤ score p q i := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at hj ⊢
    have ha : Inside N (i+n) := by
      intro m hm
      have hl := hi m hm
      have hr := hj m hm
      omega
    exact (hp.decrease hq ⟨ha,hj⟩).trans (ih ha (by omega))

/-- Propagate. -/
theorem Segment.propagate (hp : Segment N T z p) (hq : Segment N T z q)
    (hi : Inside N i) (hj : Inside N j) (hij : i ≤ j) (he : p i = q i) : p j = q j := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  subst j
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc] at hj ⊢
    have ha : Inside N (i+n) := by
      intro m hm
      have hl := hi m hm
      have hr := hj m hm
      omega
    rw [← hp.step _ ⟨ha,hj⟩,← hq.step _ ⟨ha,hj⟩,ih ha (by omega)]

/-- Uniqueness between distinct prescribed endpoint indices.
No orbit outside the finite segment is used. -/
theorem Segment.unique (hp : Segment N T z p) (hq : Segment N T z q)
    (hi : Inside N i) (hj : Inside N j) (hij : i < j)
    (h₁ : (p i).1 = (q i).1) (h₂ : (p j).1 = (q j).1) : EqOn p q (Icc i j) := by
  have hl : Inside N (i+1) := by
    intro m hm
    have h := hi m hm
    have h' := hj m hm
    omega
  have hi' : Leg N i := ⟨hi,hl⟩
  have hs := hp.antitone hq hl hj (by omega)
  have hh := hp.loss hq hi'
  have hsi : score p q i = 0 := by rw [score,h₁,sub_self,inner_zero_left,neg_zero]
  have hsj : score p q j = 0 := by rw [score,h₂,sub_self,inner_zero_left,neg_zero]
  have hv : (p i).2 = (q i).2 := by
    by_contra he
    have ht := half_pos (add_pos (Table.tau1_pos (hp.hit _ hi'))
      (Table.tau1_pos (hq.hit _ hi')))
    have hy := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)))
    linarith only [hy,hsi,hsj,hh,hs]
  intro k hk
  have hk' : Inside N k := fun m hm =>
    ⟨(hi m hm).1.trans hk.1,hk.2.trans (hj m hm).2⟩
  exact hp.propagate hq hi hk' hk.1 (Prod.ext h₁ hv)

/-- Uniqueness of the bilateral segment in the same lift. -/
theorem Segment.unique_all (hp : Segment none T z p) (hq : Segment none T z q)
    (hT : T.FiniteHorizon) : p = q := by
  obtain ⟨v,rfl⟩ := hp.bilateral
  obtain ⟨w,rfl⟩ := hq.bilateral
  have ha : Agree w v univ := agree_iff.mpr ⟨0,fun i _ => by rw [hp.word,hq.word,add_zero]; exact ⟨rfl,rfl⟩⟩
  have he (k : ℤ) : D w v k = 0 :=
    le_antisymm ((ha.mono (subset_univ (Iic k))).past_sign hT)
      ((ha.mono (subset_univ (Ici k))).future_sign hT)
  have hh (k : ℤ) :=
    ha.equal_of_no_drop (mem_univ k) (mem_univ _) ((he k).trans (he _).symm)
  funext k
  have hn : dq w v k = 0 := by simpa using (hh (k-1)).2
  rw [dq,Orbit.radial,Orbit.radial,hp.word,hq.word,sub_sub_sub_cancel_right] at hn
  exact Prod.ext (sub_eq_zero.mp hn) (sub_eq_zero.mp (hh k).1)

/-- For Lemma 20.1. Uniqueness on all prescribed indices in either case. -/
theorem Crossed.unique (hp : Crossed N w u p) (hq : Crossed N w u q)
    (hT : T.FiniteHorizon) : EqOn p q {i | Inside N i} := by
  cases N with
  | none => rw [hp.toSegment.unique_all hq.toSegment hT]; exact fun _ _ => rfl
  | some n =>
    have h₁ : Inside (some n) (-(n:ℤ)) := by intro m hm; cases hm; omega
    have h₂ : Inside (some n) n := by intro m hm; cases hm; omega
    have hm := hp.middle n rfl
    have hu := hp.toSegment.unique hq.toSegment h₁ h₂ (hm.1.trans hm.2)
      ((hp.ends _ rfl).1.trans (hq.ends _ rfl).1.symm)
      ((hp.ends _ rfl).2.trans (hq.ends _ rfl).2.symm)
    exact fun i hi => hu (hi n rfl)

end Flows.Billiards3D.Section.Polygon
end

/- The crossing theorem at a small displacement in one lift. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {p : States} {N : Option ℕ} {β e t : ℝ}

/-- Error in lifted collision states at zero. -/
def Near (p : States) (w : Orbit T) (t : ℝ) : Prop :=
  ‖(p 0).1 - w.q 0‖ ≤ t ∧ ‖(p 0).2 - w.v 0‖ ≤ t

/-- Near. -/
theorem Close.near {x : Positions} (h : Close w x t) (hm : Interior N 0) :
    Near (states T N x) w t := by
  unfold Near
  rw [states_eq _ _ hm.right]
  exact h

variable (d : Control T)

/-- Existence, clearance and displacement for a common lift.
This applies to every finite positive radius and the bilateral word. -/
theorem crossing (hβ : 0 < β) (hρ : 3*β ≤ rate d) (he : 0 < e) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (N : Option ℕ) (w u : Orbit T) (t : ℝ),
      Interior N 0 → Protected w β e → Protected u β e → w.ball 0 = u.ball 0 →
      ‖w.q 0-u.q 0‖ ≤ t → ‖w.v 0-u.v 0‖ ≤ t → H*t*(1+exp β) ≤ e/2 →
      ∃ p : States, Crossed N w u p ∧ Near p w (H*t) ∧ Near p u (H*t) ∧
        ∀ i, Interior N i → Cleared T (splice w u) p i (e/2*scale β i) := by
  obtain ⟨H,hH,hh⟩ := follow d hβ hρ he
  refine ⟨H,hH,fun N w u t hm hw hu ha hq hv hs => ?_⟩
  obtain ⟨x,hx⟩ := joined hm ha
  have h := hh N w u x t hw hu hx hq hv
  exact ⟨states T N x,h.crossed hw hu hβ.le he hs,h.start.near hm,h.finish.near hm,
    fun _ hi => h.cleared hw hu hβ.le he hs hi⟩

end Flows.Billiards3D.Section.Polygon
end
