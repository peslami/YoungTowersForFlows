import Flows.Billiards3D.Exchange.Follow

/-! # Lower incidence and reflection including the join -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- Small step. -/
theorem small_step (hb : 0 ≤ β) (ht : 0 ≤ t) (hs : t*(1+exp β) ≤ e/2) (i : ℤ) :
    t*scale β i + t*scale β (i-1) ≤ e/2*scale β i := by
  have h₀ := scale_step hb (i-1)
  rw [sub_add_cancel] at h₀
  linarith only [mul_le_mul_of_nonneg_left h₀ ht,mul_le_mul_of_nonneg_right hs (scale_pos β i).le]

/-- A lower bound on the jump from one reference trajectory. -/
theorem jump_lower (hw : Protected w β e) (hb : 0 ≤ β) (ht : 0 ≤ t)
    (hs : t*(1+exp β) ≤ e/2) (hl : ‖b w x (i-1)‖ ≤ t*scale β (i-1))
    (hr : ‖b w x i‖ ≤ t*scale β i) : e*scale β i ≤ ‖jump x i‖ := by
  have hu := ((norm_sub_le _ _).trans (add_le_add hr hl)).trans (small_step hb ht hs i)
  have hj : w.v i - w.v (i-1) = jump x i - (b w x i-b w x (i-1)) := by
    unfold jump b
    abel
  have hv := w.turning (i-1)
  rw [sub_add_cancel] at hv
  have hp := norm_nonneg (b w x i-b w x (i-1))
  rw [hj] at hv
  linarith only [hp,hv,hu,hw.cosine i,norm_sub_le (jump x i) (b w x i-b w x (i-1))]

/-- The joining collision uses the incoming reference at zero.
For every other interior index both legs come from the same half word. -/
theorem Follow.jump_lower (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β)
    (hs : t*(1+exp β) ≤ e/2) (hi : Interior N i) : e*scale β i ≤ ‖jump x i‖ := by
  rcases lt_trichotomy i 0 with h₁|h₀|h₂
  · exact Polygon.jump_lower hw hb h.nonneg hs (h.before _ hi.left (by omega)).2
      (h.before _ hi.right h₁).2
  · subst i
    apply Polygon.jump_lower hw hb h.nonneg hs (h.before _ hi.left (by decide)).2
    rw [scale_zero,mul_one]
    exact h.start.2
  exact Polygon.jump_lower hu hb h.nonneg hs (h.after _ hi.left (by omega)).2
    (h.after _ hi.right h₂.le).2

/-- Reflection at an interior vertex.
The normal is the one used by the collision map. -/
structure Bounce (T : Table) (a : Word T) (x : Positions) (i : ℤ) (r : ℝ) : Prop where
  sphere : ‖x i - T.ctr (a i).1 (a i).2‖ = T.radius (a i).1
  out : r ≤ ⟪velocity x i,T.nrm (x i)⟫
  incoming : ⟪velocity x (i-1),T.nrm (x i)⟫ ≤ -r
  reflect : velocity x i = velocity x (i-1) -
    (2*⟪velocity x (i-1),T.nrm (x i)⟫) • T.nrm (x i)

/-- Every interior vertex is a genuine collision. -/
theorem Follow.bounce (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) (hi : Interior N i) :
    Bounce T (splice w u) x i (e/2*scale β i) := by
  have hj := h.jump_lower hw hu hb hs hi
  have hp := (mul_pos he (scale_pos β i)).trans_le hj
  obtain ⟨ha,hl,hr⟩ := active (h.corner i hi) h.near (h.positive _) (h.positive _) hp
  have hsph : ‖x i - T.ctr (splice w u i).1 (splice w u i).2‖ =
      T.radius (splice w u i).1 := by
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_pos (T.radius_pos _),unit_norm hp,mul_one]
  have hn : T.nrm (x i) = unit (jump x i) := by
    rw [Table.nrm_eq hsph,ha,inv_smul_smul₀ (T.radius_pos _).ne']
  refine ⟨hsph,?_,?_,?_⟩
  · rw [hn,hl]
    linarith only [hj]
  · rw [hn,hr]
    linarith only [hj]
  rw [hn,hr,mul_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),neg_smul,
    sub_neg_eq_add,unit_scale hp,jump]
  abel

end Flows.Billiards3D.Section.Polygon
end

/- Sign of the two incidence factors including the finite ends. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- Contact normal. -/
theorem contact_normal (w : Orbit T) (i : ℤ) : T.nrm (w.q i) = w.normal i :=
  Table.nrm_eq (w.sphere i)

/-- Velocity error. -/
theorem velocity_error (w : Orbit T) (i j : ℤ) (x : Positions) :
    |⟪velocity x i,w.normal j⟫-⟪w.v i,w.normal j⟫| ≤ ‖b w x i‖ := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [w.normal_unit,mul_one]; rfl)

/-- Departure from the prescribed first collision or a reflection. -/
theorem Follow.outgoing (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) (hi : Leg N i) :
    ‖x i - T.ctr (splice w u i).1 (splice w u i).2‖ = T.radius (splice w u i).1 ∧
    e/2*scale β i ≤ ⟪velocity x i,T.nrm (x i)⟫ := by
  by_cases h₀ : ∃ n : ℕ, N = some n ∧ i = -(n:ℤ)
  · obtain ⟨n,hn,hi'⟩ := h₀
    have hneg := hi'.trans_lt (h.middle n hn).1
    have hx : x i = w.q i := by rw [hi']; exact (h.ends n hn).1
    rw [splice_left _ _ hneg.le,hx,contact_normal]
    refine ⟨w.sphere _,?_⟩
    have hm := (h.before _ hi hneg).2
    have hp := (le_add_of_nonneg_right
      (mul_nonneg h.nonneg (scale_pos β (i-1)).le)).trans (small_step hb h.nonneg hs i)
    have hu' := (abs_le.mp ((velocity_error w i i x).trans (hm.trans hp))).1
    have hc := hw.cosine i
    unfold Orbit.cosine at hc
    linarith only [hc,hu']
  have hj : Interior N i := by
    intro n hn
    have ht := hi.1 n hn
    have ha := hi.2 n hn
    have hne : i ≠ -(n:ℤ) := fun e => h₀ ⟨n,hn,e⟩
    omega
  have hh := h.bounce hw hu hb he hs hj
  exact ⟨hh.sphere,hh.out⟩

/-- Arrival at the prescribed last collision or a reflection. -/
theorem Follow.incoming (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) (hi : Leg N i) :
    ‖x (i+1) - T.ctr (splice w u (i+1)).1 (splice w u (i+1)).2‖ =
      T.radius (splice w u (i+1)).1 ∧
    ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ -(e/2*scale β (i+1)) := by
  by_cases h₀ : ∃ n : ℕ, N = some n ∧ i+1 = n
  · obtain ⟨n,hn,hi'⟩ := h₀
    have hpos := (h.middle n hn).2.trans_eq hi'.symm
    have hx : x (i+1) = u.q (i+1) := by rw [hi']; exact (h.ends n hn).2
    rw [splice_right h.common hpos.le,hx,contact_normal]
    refine ⟨u.sphere _,?_⟩
    have hm := (h.after _ hi (by omega)).2
    have hp := (le_add_of_nonneg_left
      (mul_nonneg h.nonneg (scale_pos β (i+1)).le)).trans (small_step hb h.nonneg hs (i+1))
    rw [add_sub_cancel_right] at hp
    have hu' := (abs_le.mp ((velocity_error u i (i+1) x).trans (hm.trans hp))).2
    rw [u.incoming_cosine] at hu'
    linarith only [hu.cosine (i+1),hu']
  have hj : Interior N (i+1) := by
    intro n hn
    have ht := hi.1 n hn
    have ha := hi.2 n hn
    have hne : i+1 ≠ n := fun e => h₀ ⟨n,hn,e⟩
    omega
  have hh := h.bounce hw hu hb he hs hj
  exact ⟨hh.sphere,by simpa only [add_sub_cancel_right] using hh.incoming⟩

end Flows.Billiards3D.Section.Polygon
end

/- Comparison at the same fraction of two flights. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- Fraction. -/
theorem fraction {x y v : E3} {L : ℝ} (h : y = x + L • v) (s : ℝ) :
    x + (s*L) • v = (1-s) • x + s • y := by
  rw [h,smul_add,sub_smul,one_smul,mul_smul]
  abel

/-- Uniform position error from the two endpoint errors. -/
theorem interpolation {r s : ℝ} (hl : 0 < length x i) (hs : s ∈ Icc 0 1)
    (ha : ‖a w x i‖ ≤ r) (hb : ‖a w x (i+1)‖ ≤ r) :
    ‖(x i + (s*length x i) • velocity x i) - (w.q i + (s*w.length i) • w.v i)‖ ≤ r := by
  rw [fraction (flight hl),fraction (w.flight i),add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hb hs.1)).trans_eq (by ring)

/-- Clearance of a closed polygonal flight.
The two incident balls are excluded from this test. -/
def Far (T : Table) (z : Word T) (x : Positions) (i : ℤ) (r : ℝ) :=
  ∀ k : Label T, k ≠ z i → k ≠ z (i+1) → ∀ s ∈ Icc 0 (length x i),
    T.radius k.1 + r ≤ ‖x i + s • velocity x i - T.ctr k.1 k.2‖

/-- The other balls retain half the reference clearance. -/
theorem transfer {z : Word T} {r : ℝ} (hl : 0 < length x i)
    (h₁ : z i = w.ball i) (h₂ : z (i+1) = w.ball (i+1))
    (h : w.Far i (2*r)) (ha : ‖a w x i‖ ≤ r) (hb : ‖a w x (i+1)‖ ≤ r) :
    Far T z x i r := by
  intro k hk hk' s hs
  rw [h₁] at hk
  rw [h₂] at hk'
  let p := s/length x i
  have hp : p ∈ Icc 0 1 := ⟨div_nonneg hs.1 hl.le,(div_le_one hl).mpr hs.2⟩
  have hq := h k hk hk' (p*w.length i) ⟨mul_nonneg hp.1 (w.length_pos _).le,
    mul_le_of_le_one_left (w.length_pos _).le hp.2⟩
  have he := interpolation hl hp ha hb
  rw [show p*length x i = s by exact div_mul_cancel₀ _ hl.ne'] at he
  change T.radius k.1 + 2*r ≤ ‖w.q i + (p*w.length i) • w.v i - T.ctr k.1 k.2‖ at hq
  have hu := norm_sub_le_norm_sub_add_norm_sub
    (w.q i + (p*w.length i) • w.v i) (x i + s • velocity x i) (T.ctr k.1 k.2)
  rw [norm_sub_rev] at he
  linarith only [hq,he,hu]

/-- Far shift. -/
theorem far_shift {r : ℝ} {j k : ℤ} (h : (w.shift j).Far k r) : w.Far (j+k) r := by
  intro y hy hy' s hs
  rw [add_assoc] at hy'
  exact h y hy hy' s hs

/-- Outgoing. -/
theorem Protected.outgoing (h : Protected w β e) (i : ℤ) : w.Far i (e*scale β i) := by
  have ht := far_shift (h i).2.2.2
  rwa [add_zero] at ht

/-- Incoming. -/
theorem Protected.incoming (h : Protected w β e) (i : ℤ) : w.Far i (e*scale β (i+1)) := by
  have ht := far_shift (h (i+1)).2.2.1
  rwa [show i+1+(-1) = i by omega] at ht

end Flows.Billiards3D.Section.Polygon
end

/- The two clearance bounds at each closed edge. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- Small pair. -/
theorem small_pair (hb : 0 ≤ β) (ht : 0 ≤ t) (hs : t*(1+exp β) ≤ e/2) (i : ℤ) :
    t*scale β i + t*scale β (i+1) ≤ e/2*scale β i ∧
    t*scale β i + t*scale β (i+1) ≤ e/2*scale β (i+1) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (scale_prev hb i) ht,
      mul_le_mul_of_nonneg_right hs (scale_pos β i).le]
  rw [add_comm]
  simpa only [add_sub_cancel_right] using small_step hb ht hs (i+1)

/-- Retain. -/
theorem retain {z : Word T} (hl : 0 < length x i)
    (h₁ : z i = w.ball i) (h₂ : z (i+1) = w.ball (i+1))
    (hw : Protected w β e) (hb : 0 ≤ β) (ht : 0 ≤ t) (hs : t*(1+exp β) ≤ e/2)
    (ha : ‖a w x i‖ ≤ t*scale β i) (ha' : ‖a w x (i+1)‖ ≤ t*scale β (i+1)) :
    Far T z x i (e/2*scale β i) ∧ Far T z x i (e/2*scale β (i+1)) := by
  obtain ⟨hp,hq⟩ := small_pair hb ht hs i
  have h₀ := ha.trans (le_add_of_nonneg_right (mul_nonneg ht (scale_pos β (i+1)).le))
  have h₃ := ha'.trans (le_add_of_nonneg_left (mul_nonneg ht (scale_pos β i).le))
  exact ⟨transfer hl h₁ h₂ ((hw.outgoing i).mono (by linarith only [])) (h₀.trans hp) (h₃.trans hp),
    transfer hl h₁ h₂ ((hw.incoming i).mono (by linarith only [])) (h₀.trans hq) (h₃.trans hq)⟩

/-- Both scales hold along each flight on the joined word. -/
theorem Follow.far (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β)
    (hs : t*(1+exp β) ≤ e/2) (hi : Leg N i) :
    Far T (splice w u) x i (e/2*scale β i) ∧ Far T (splice w u) x i (e/2*scale β (i+1)) := by
  rcases lt_or_ge i 0 with hi'|hi'
  · exact retain (h.positive i) (splice_left w u hi'.le) (splice_left w u (by omega))
      hw hb h.nonneg hs (h.initial_left hi hi') (h.before i hi hi').1
  exact retain (h.positive i) (splice_right h.common hi') (splice_right h.common (by omega))
    hu hb h.nonneg hs (h.initial_right hi hi') (h.after i hi hi').1

end Flows.Billiards3D.Section.Polygon
end

/- No other collision or tangency on an open minimizing flight. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {z : Word T} {x : Positions}
    {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- Geometric conditions on one flight.
The signs use the unnormalized radial vector at each endpoint. -/
structure Transverse (T : Table) (z : Word T) (x : Positions) (i : ℤ) : Prop where
  pos : 0 < length x i
  start : ‖x i - T.ctr (z i).1 (z i).2‖ = T.radius (z i).1
  depart : 0 < ⟪velocity x i,x i - T.ctr (z i).1 (z i).2⟫
  finish : ‖x (i+1) - T.ctr (z (i+1)).1 (z (i+1)).2‖ = T.radius (z (i+1)).1
  arrive : ⟪velocity x i,x (i+1) - T.ctr (z (i+1)).1 (z (i+1)).2⟫ < 0
  clearance : ∃ r : ℝ, 0 < r ∧ Far T z x i r

/-- Transverse. -/
theorem Follow.transverse (h : Follow N w u x β t)
    (hw : Protected w β e) (hu : Protected u β e) (hb : 0 ≤ β) (he : 0 < e)
    (hs : t*(1+exp β) ≤ e/2) (hi : Leg N i) : Transverse T (splice w u) x i := by
  have hp := mul_pos (half_pos he) (scale_pos β i)
  obtain ⟨h₁,h₁'⟩ := h.outgoing hw hu hb he hs hi
  obtain ⟨h₂,h₂'⟩ := h.incoming hw hu hb he hs hi
  rw [Table.nrm_eq h₁,real_inner_smul_right] at h₁'
  rw [Table.nrm_eq h₂,real_inner_smul_right] at h₂'
  refine ⟨h.positive i,h₁,?_,h₂,?_,_,hp,(h.far hw hu hb hs hi).1⟩
  · exact pos_of_mul_pos_right (hp.trans_le h₁') (inv_pos.mpr (T.radius_pos _)).le
  by_contra! hle
  have hh := h₂'.trans_lt (neg_neg_of_pos (mul_pos (half_pos he) (scale_pos _ _)))
  exact hh.not_ge (mul_nonneg (inv_pos.mpr (T.radius_pos _)).le hle)

/-- Distance line. -/
theorem distance_line {q v c : E3} {r s : ℝ} (hv : ‖v‖ = 1) (hq : ‖q-c‖ = r)
    (hs : 0 < s*⟪v,q-c⟫) : r < ‖q + s • v - c‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [line_sq hv,hq]
  linarith only [hs,sq_nonneg s]

/-- Every other point of the open flight lies strictly outside all balls. -/
theorem Transverse.outside (h : Transverse T z x i) {s : ℝ}
    (hs : 0 < s) (hl : s < length x i) (k : Label T) :
    T.radius k.1 < ‖x i + s • velocity x i - T.ctr k.1 k.2‖ := by
  have hv := velocity_unit h.pos
  by_cases h₁ : k = z i
  · subst k
    exact distance_line hv h.start (mul_pos hs h.depart)
  by_cases h₂ : k = z (i+1)
  · subst k
    have hh : x i + s • velocity x i = x (i+1) + (s-length x i) • velocity x i := by
      rw [flight h.pos,sub_smul]
      abel
    rw [hh]
    exact distance_line hv h.finish (mul_pos_of_neg_of_neg (sub_neg.mpr hl) h.arrive)
  obtain ⟨r,hr,hf⟩ := h.clearance
  exact (lt_add_of_pos_right _ hr).trans_le (hf k h₁ h₂ s ⟨hs.le,hl.le⟩)

/-- State leaving the first vertex of a polygonal flight. -/
def state (x : Positions) (i : ℤ) := (x i,velocity x i)

/-- Outgoing. -/
theorem Transverse.outgoing (h : Transverse T z x i) : state x i ∈ T.MPos :=
  ⟨velocity_unit h.pos,_,_,h.start,h.depart⟩

/-- Contact. -/
theorem Transverse.contact (h : Transverse T z x i) :
    T.IsCol (state x i) (z (i+1)).1 (z (i+1)).2 (length x i) := by
  refine ⟨h.pos,?_⟩
  simp only [state,← flight h.pos]
  exact ⟨h.finish,h.arrive⟩

/-- Hit. -/
theorem Transverse.hit (h : Transverse T z x i) : T.HasCol (state x i) :=
  ⟨_,_,_,h.contact⟩

/-- The designated label gives the first contact. -/
theorem Transverse.time (h : Transverse T z x i) : T.tau1 (state x i) = length x i := by
  refine le_antisymm (Table.tau1_le h.contact) (le_of_not_gt ?_)
  intro ht
  obtain ⟨j,v,hj⟩ := Table.isCol_tau1 h.hit
  exact (h.outside hj.1 ht (j,v)).ne hj.2.1.symm

/-- Clear. -/
theorem Transverse.clear (h : Transverse T z x i) : T.NoTang (state x i) := by
  rintro s hs hl ⟨j,v,hj,_⟩
  rw [h.time] at hl
  exact (h.outside hs hl (j,v)).ne hj.symm

/-- Map. -/
theorem Transverse.map (h : Transverse T z x i) :
    T.F (state x i) = (x (i+1),velocity x i -
      (2*⟪velocity x i,T.nrm (x (i+1))⟫) • T.nrm (x (i+1))) := by
  rw [Table.F_eq h.hit,h.time]
  simp only [state,← flight h.pos]

end Flows.Billiards3D.Section.Polygon
end
