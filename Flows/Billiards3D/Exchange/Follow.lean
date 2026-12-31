import Flows.Billiards3D.Exchange.Track
import Flows.Billiards3D.Exchange.Tests

/-! # Uniform bounds from a shared endpoint or an infinite word -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w : Orbit T} {x : Positions} {i : ℤ} {t : ℝ} (d : Control T)

/-- Scalar prefactor including one additional flight. -/
def prefactor := exp (rate d * width d) * exp (rate d)

/-- Prefactor pos. -/
theorem prefactor_pos : 0 < prefactor d := mul_pos (exp_pos _) (exp_pos _)

/-- Scalar bound. -/
theorem Close.scalar_bound (h : Close w x t) : |scalar w x 0| ≤ t^2 := by
  rw [scalar,abs_neg,sq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul h.1 h.2 (norm_nonneg _) ((norm_nonneg _).trans h.1))

/-- Uniform scalar decrease for every flight in either half word. -/
theorem exp_drop (hc : Close w x t)
    (h : (0 ≤ i ∧ Part w x 0 (i+1) ∧ 0 ≤ scalar w x (i+1)) ∨
      (i < 0 ∧ Part w x i 0 ∧ scalar w x i ≤ 0)) :
    Part w x i (i+1) ∧ scalar w x i - scalar w x (i+1) ≤
      prefactor d * exp (-rate d * |(i:ℝ)|) * t^2 := by
  have hp := rate_pos d
  rcases h with ⟨hi,ha,hs⟩|⟨hi,ha,hs⟩
  · refine ⟨ha.mono hi le_rfl,?_⟩
    have ht := (contraction d (ha.mono le_rfl (by omega : i ≤ i+1)) hi).1
    rw [Int.cast_zero,sub_zero] at ht
    rw [abs_of_nonneg (by exact_mod_cast hi : (0:ℝ) ≤ i)]
    have hg : exp (rate d * width d) ≤ prefactor d :=
      le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr hp.le)
    exact (sub_le_self _ hs).trans (ht.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
      (max_le ((le_abs_self _).trans hc.scalar_bound) (sq_nonneg _))
      (le_max_right _ _) (mul_nonneg (prefactor_pos d).le (exp_pos _).le)))
  refine ⟨ha.mono le_rfl (by omega),?_⟩
  have ht := (contraction d (ha.mono (by omega : i ≤ i+1) le_rfl) (by omega)).2
  have he : exp (rate d * width d) * exp (-rate d * (((0:ℤ):ℝ)-↑(i+1))) =
      prefactor d * exp (-rate d * |(i:ℝ)|) := by
    unfold prefactor
    rw [abs_of_neg (by exact_mod_cast hi : (i:ℝ) < 0),← exp_add,← exp_add,← exp_add]
    push_cast
    congr 1
    ring
  rw [he] at ht
  refine le_trans (by linarith only [hs] : scalar w x i - scalar w x (i+1) ≤
    -scalar w x (i+1)) (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (max_le ((neg_le_abs _).trans hc.scalar_bound) (sq_nonneg _))
    (mul_nonneg (prefactor_pos d).le (exp_pos _).le)

end Flows.Billiards3D.Section.Polygon
end

/- Removing the weight from the vertex estimate. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

/-- Scale at an integer index. -/
def scale (β : ℝ) (i : ℤ) := exp (-β * |(i:ℝ)|)

/-- Scale pos. -/
theorem scale_pos (β : ℝ) (i : ℤ) : 0 < scale β i := exp_pos _

/-- Scale step. -/
theorem scale_step {β : ℝ} (hb : 0 ≤ β) (i : ℤ) : scale β i ≤ exp β * scale β (i+1) := by
  unfold scale
  rw [← exp_add,exp_le_exp,Int.cast_add,Int.cast_one]
  have hs := abs_add_le (i:ℝ) 1
  rw [abs_one] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hb]

/-- Scale prev. -/
theorem scale_prev {β : ℝ} (hb : 0 ≤ β) (i : ℤ) : scale β (i+1) ≤ exp β * scale β i := by
  unfold scale
  rw [← exp_add,exp_le_exp,Int.cast_add,Int.cast_one]
  have hs := abs_sub (i+1:ℝ) 1
  rw [abs_one,add_sub_cancel_right] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hb]

/-- Scale cube. -/
theorem scale_cube {β ρ : ℝ} (hb : 3*β ≤ ρ) (i : ℤ) :
    scale ρ i ≤ scale β i ^ 3 := by
  unfold scale
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (i:ℝ))]

/-- Scale square. -/
theorem scale_square {β ρ : ℝ} (hb : 2*β ≤ ρ) (i : ℤ) :
    scale ρ i ≤ scale β i ^ 2 := by
  unfold scale
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (i:ℝ))]

variable {T : Table} (d : Control T)

/-- Position estimate. -/
theorem position_estimate {β e t y c : ℝ} {i : ℤ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (he : 0 < e) (hβ : 3*β ≤ rate d)
    (hc : e*scale β (i+1) ≤ c)
    (ha : c*y^2 ≤ d.R * (prefactor d * scale (rate d) i * t^2)) :
    y ≤ √(d.R*prefactor d*exp (rate d)/e) * t * scale β (i+1) := by
  have hr := d.radius_pos
  have hu := prefactor_pos d
  have hs := scale_pos β (i+1)
  have hq := (scale_step (rate_pos d).le i).trans
    (mul_le_mul_of_nonneg_left (scale_cube hβ (i+1)) (exp_pos _).le)
  apply (sq_le_sq₀ hy (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀' he]
  apply (mul_le_mul_iff_right₀ hs).mp
  have hv := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ha
  linarith only [hv,mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ d.R*prefactor d*t^2)]

/-- Velocity estimate. -/
theorem velocity_estimate {β t y : ℝ} {i : ℤ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hβ : 2*β ≤ rate d)
    (ha : d.δ/2*y^2 ≤ prefactor d * scale (rate d) i * t^2) :
    y ≤ √(prefactor d/(d.δ/2)) * t * scale β i := by
  have hd := half_pos d.gap.1
  have hu := prefactor_pos d
  have hs := scale_pos β i
  apply (sq_le_sq₀ hy (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀' hd]
  linarith only [ha,mul_le_mul_of_nonneg_left (scale_square hβ i)
    (by positivity : 0 ≤ prefactor d*t^2)]

end Flows.Billiards3D.Section.Polygon
end

/- Common bounds for the two half words. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} (d : Control T)

include d in
/-- Velocity and terminal position estimates for either word. -/
theorem edge {β e : ℝ} (hβ : 0 < β) (hρ : 3*β ≤ rate d) (he : 0 < e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w : Orbit T) (x : Positions) (t : ℝ) (i : ℤ),
      e*scale β (i+1) ≤ w.cosine (i+1) → Close w x t →
      ((0 ≤ i ∧ Part w x 0 (i+1) ∧ 0 ≤ scalar w x (i+1)) ∨
       (i < 0 ∧ Part w x i 0 ∧ scalar w x i ≤ 0)) →
      ‖a w x (i+1)‖ ≤ B * t * scale β (i+1) ∧
      ‖b w x i‖ ≤ B * t * scale β i := by
  let A := √(d.R*prefactor d*exp (rate d)/e)
  let V := √(prefactor d/(d.δ/2))
  refine ⟨max 1 (max A V), le_max_left _ _,fun w x t i hw hc h => ?_⟩
  obtain ⟨ha,hs⟩ := exp_drop d hc h
  have ht := (norm_nonneg _).trans hc.1
  have hp := step d ha (show i ∈ Ico i (i+1) by simp)
  have hq := hp.2.trans (mul_le_mul_of_nonneg_left hs d.radius_pos.le)
  constructor
  · exact (position_estimate d ht (norm_nonneg _) he hρ hw hq).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left A V)) ht)
        (scale_pos _ _).le)
  have hu := hp.1.trans hs
  exact (velocity_estimate d (i := i) ht (norm_nonneg _)
    (by linarith only [hβ,hρ] : 2*β ≤ rate d) hu).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right A V)) ht)
        (scale_pos _ _).le)

end Flows.Billiards3D.Section.Polygon
end

/-! Stationary polygons with prescribed finite or infinite ends. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ}

/-- Finite radius or a bilateral word.
The absent radius denotes the full set of integers. -/
def Inside (N : Option ℕ) (i : ℤ) : Prop :=
  ∀ n : ℕ, N = some n → -(n:ℤ) ≤ i ∧ i ≤ n

/-- Interior. -/
def Interior (N : Option ℕ) (i : ℤ) : Prop :=
  ∀ n : ℕ, N = some n → -(n:ℤ) < i ∧ i < n

/-- Leg. -/
def Leg (N : Option ℕ) (i : ℤ) : Prop := Inside N i ∧ Inside N (i+1)

/-- Inside. -/
theorem Interior.inside (hi : Interior N i) : Inside N i :=
  fun n hn => ⟨(hi n hn).1.le,(hi n hn).2.le⟩

/-- Left. -/
theorem Interior.left (hi : Interior N i) : Leg N (i-1) := by
  refine ⟨fun n hn => ?_,by rw [sub_add_cancel]; exact hi.inside⟩
  have := hi n hn
  omega

/-- Right. -/
theorem Interior.right (hi : Interior N i) : Leg N i := by
  refine ⟨hi.inside,fun n hn => ?_⟩
  have := hi n hn
  omega

/-- The past word followed by the future word. -/
def splice (w u : Orbit T) : Word T := fun i => if i ≤ 0 then w.ball i else u.ball i

/-- Splice left. -/
theorem splice_left (w u : Orbit T) (hi : i ≤ 0) : splice w u i = w.ball i := ite_eq_left hi

/-- Splice right. -/
theorem splice_right (hc : w.ball 0 = u.ball 0) (hi : 0 ≤ i) : splice w u i = u.ball i := by
  rcases hi.eq_or_lt with rfl|hp
  · exact (splice_left _ _ le_rfl).trans hc
  exact ite_eq_right hp.not_ge

/-- On ball. -/
theorem on_ball (w : Orbit T) (i : ℤ) : w.q i ∈ zone T (w.ball i) := by
  rw [zone,Metric.mem_closedBall,dist_eq_norm,Orbit.q,w.sphere]

/-- A stationary polygon at every interior index. -/
structure Joined (N : Option ℕ) (w u : Orbit T) (x : Positions) : Prop where
  middle : Interior N 0
  common : w.ball 0 = u.ball 0
  near : x ∈ sites T (splice w u)
  corner : ∀ i, Interior N i → Corner T (splice w u) x i
  ends : ∀ n : ℕ, N = some n → x (-(n:ℤ)) = w.q (-(n:ℤ)) ∧ x n = u.q n

/-- Existence before testing the open flights. -/
theorem joined (hm : Interior N 0) (hc : w.ball 0 = u.ball 0) : ∃ x, Joined N w u x := by
  cases N with
  | none =>
    obtain ⟨x,hx,h⟩ := bilateral T (splice w u)
    exact ⟨x,hm,hc,hx,fun i _ => h i,fun _ he => by cases he⟩
  | some n =>
    have hl := hm n rfl
    have ha : w.q (-(n:ℤ)) ∈ zone T (splice w u (-(n:ℤ))) := by
      rw [splice_left _ _ hl.1.le]
      exact on_ball _ _
    have hz : u.q n ∈ zone T (splice w u n) := by
      rw [splice_right hc hl.2.le]
      exact on_ball _ _
    obtain ⟨x,hx,h⟩ := finite (hl.1.trans hl.2) ha hz
    refine ⟨x,hm,hc,hx.1,fun i hi => h i (hi n rfl),fun m he => ?_⟩
    cases he
    exact hx.2

/-- Positive. -/
theorem Joined.positive (h : Joined N w u x) (i : ℤ) : 0 < length x i := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  apply hd.1.trans_le
  apply separation hd h.near
  by_cases hi : i < 0
  · rw [splice_left _ _ hi.le,splice_left _ _ (by omega : i+1 ≤ 0)]
    exact distinct _ _
  rw [splice_right h.common (by omega : 0 ≤ i),splice_right h.common (by omega : 0 ≤ i+1)]
  exact distinct _ _

/-- Support. -/
theorem Joined.support (h : Joined N w u x) (hi : Interior N i) :
    ∀ y ∈ zone T (splice w u i), 0 ≤ ⟪jump x i,x i-y⟫ :=
  variation (h.corner i hi) (h.near i) (h.positive _) (h.positive _)

end Flows.Billiards3D.Section.Polygon
end

/- The endpoint signs are valid on both sides of the join. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ}

/-- Past. -/
theorem Joined.past (h : Joined N w u x) (hi : Inside N i) : Part w x i 0 := by
  constructor
  · intro j hj
    rw [← splice_left w u hj.2]
    exact h.near j
  intro j hj
  have hj' : Interior N j := by
    intro n hn
    exact ⟨(hi n hn).1.trans_lt hj.1,hj.2.trans_lt (h.middle n hn).2⟩
  apply h.support hj'
  rw [splice_left w u hj.2]
  exact on_ball w j

/-- Future. -/
theorem Joined.future (h : Joined N w u x) (hi : Inside N i) : Part u x 0 i := by
  constructor
  · intro j hj
    rw [← splice_right h.common hj.1]
    exact h.near j
  intro j hj
  by_cases he : ∃ n : ℕ, N = some n ∧ j = n
  · obtain ⟨n,hn,rfl⟩ := he
    rw [a,(h.ends n hn).2,sub_self,inner_zero_right]
  have hj' : Interior N j := by
    intro n hn
    exact ⟨(h.middle n hn).1.trans hj.1,lt_of_le_of_ne
      (hj.2.trans (hi n hn).2) (fun hh => he ⟨n,hn,hh⟩)⟩
  apply h.support hj'
  rw [splice_right h.common hj.1.le]
  exact on_ball u j

variable (d : Control T)

include d in
/-- Sign on the past word including the joining jump. -/
theorem Joined.left (h : Joined N w u x) (hi : Inside N i) (hu : i ≤ 0) :
    scalar w x i ≤ 0 := by
  apply past_sign d
  cases N with
  | none =>
    exact Or.inr (fun j _ => (h.past (i := j) (fun n hn => by cases hn)).mono le_rfl hu)
  | some n =>
    have ha : Inside (some n) (-(n:ℤ)) := by
      intro m hm
      cases hm
      omega
    exact Or.inl ⟨-(n:ℤ),(hi n rfl).1,(h.past ha).mono le_rfl hu,(h.ends n rfl).1⟩

include d in
/-- Sign on the future word. -/
theorem Joined.right (h : Joined N w u x) (hi : Inside N i) (hl : 0 ≤ i) :
    0 ≤ scalar u x i := by
  apply future_sign d
  cases N with
  | none =>
    exact Or.inr (fun j _ => (h.future (i := j) (fun n hn => by cases hn)).mono hl le_rfl)
  | some n =>
    have ha : Inside (some n) n := by
      intro m hm
      cases hm
      omega
    exact Or.inl ⟨n,(hi n rfl).2,(h.future ha).mono hl le_rfl,(h.ends n rfl).2⟩

end Flows.Billiards3D.Section.Polygon
end

/- A common exponential bound at all indices of the word. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {N : Option ℕ} {i : ℤ} {e t β : ℝ}

/-- The clearance set of the exchange lemma. -/
def Protected (w : Orbit T) (β e : ℝ) : Prop :=
  ∀ i : ℤ, (w.shift i).Clearance (e*scale β i)

/-- Cosine. -/
theorem Protected.cosine (h : Protected w β e) (i : ℤ) : e*scale β i ≤ w.cosine i := by
  rw [Orbit.cosine,Orbit.normal,real_inner_smul_right,← div_eq_inv_mul]
  have hs := (h i).2.1
  change e * scale β i ≤ ⟪w.v (i+0),w.radial (i+0)⟫ / w.radius (i+0) at hs
  rwa [add_zero] at hs

/-- Scale zero. -/
theorem scale_zero (β : ℝ) : scale β 0 = 1 := by simp [scale]

/-- Flight and terminal position errors with prescribed decay. -/
def Accurate (w : Orbit T) (x : Positions) (β t : ℝ) (i : ℤ) : Prop :=
  ‖a w x (i+1)‖ ≤ t*scale β (i+1) ∧ ‖b w x i‖ ≤ t*scale β i

/-- Follow. -/
structure Follow (N : Option ℕ) (w u : Orbit T) (x : Positions) (β t : ℝ) : Prop
    extends Joined N w u x where
  start : Close w x t
  finish : Close u x t
  before : ∀ i, Leg N i → i < 0 → Accurate w x β t i
  after : ∀ i, Leg N i → 0 ≤ i → Accurate u x β t i

/-- Mono. -/
theorem Close.mono {s : ℝ} (hc : Close w x t) (hs : t ≤ s) : Close w x s :=
  ⟨hc.1.trans hs,hc.2.trans hs⟩

variable (d : Control T)

include d in
/-- Comparison on the entire joined word.
The constant is chosen before either trajectory or the radius of the word. -/
theorem follow (hβ : 0 < β) (hρ : 3*β ≤ rate d) (he : 0 < e) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (N : Option ℕ) (w u : Orbit T) (x : Positions) (t : ℝ),
      Protected w β e → Protected u β e → Joined N w u x →
      ‖w.q 0-u.q 0‖ ≤ t → ‖w.v 0-u.v 0‖ ≤ t → Follow N w u x β (H*t) := by
  obtain ⟨B,hb,hb'⟩ := edge d hβ hρ he
  obtain ⟨J,hj,hj'⟩ := join_bound d he
  refine ⟨B*J,one_le_mul_of_one_le_of_one_le hb hj,fun N w u x t hw hu h hq hv => ?_⟩
  have hc : e ≤ w.cosine 0 := by simpa only [scale_zero,mul_one] using hw.cosine 0
  have hl : Inside N (-1) := by simpa using h.middle.left.1
  have hr : Inside N 1 := by simpa using h.middle.right.2
  obtain ⟨h₁,h₂⟩ := hj' w u x t hc hq hv (h.past hl) (h.left d hl (by decide))
    (h.future hr) (h.right d hr (by decide))
  rw [mul_assoc]
  have ht := le_mul_of_one_le_left ((norm_nonneg _).trans h₁.1) hb
  refine ⟨h,h₁.mono ht,h₂.mono ht,fun i hi hi' => ?_,fun i hi hi' => ?_⟩
  · exact hb' w x _ i (hw.cosine _) h₁
      (Or.inr ⟨hi',h.past hi.1,h.left d hi.1 hi'.le⟩)
  exact hb' u x _ i (hu.cosine _) h₂
    (Or.inl ⟨hi',h.future hi.2,h.right d hi.2 (by omega)⟩)

/-- Nonneg. -/
theorem Follow.nonneg (h : Follow N w u x β t) : 0 ≤ t := (norm_nonneg _).trans h.start.1

/-- The first position of a flight on the past word. -/
theorem Follow.initial_left (h : Follow N w u x β t) (hi : Leg N i) (hs : i < 0) :
    ‖a w x i‖ ≤ t*scale β i := by
  by_cases he : ∃ n : ℕ, N = some n ∧ i = -(n:ℤ)
  · obtain ⟨n,hn,rfl⟩ := he
    rw [a,(h.ends n hn).1,sub_self,norm_zero]
    exact mul_nonneg h.nonneg (scale_pos _ _).le
  have hj : Leg N (i-1) := by
    refine ⟨fun n hn => ?_,by rw [sub_add_cancel]; exact hi.1⟩
    have ht := hi.1 n hn
    have hne : i ≠ -(n:ℤ) := fun e => he ⟨n,hn,e⟩
    omega
  simpa only [sub_add_cancel] using (h.before _ hj (by omega)).1

/-- The first position of a flight on the future word. -/
theorem Follow.initial_right (h : Follow N w u x β t) (hi : Leg N i) (hs : 0 ≤ i) :
    ‖a u x i‖ ≤ t*scale β i := by
  rcases hs.eq_or_lt with rfl|hp
  · rw [scale_zero,mul_one]
    exact h.finish.1
  have hj : Leg N (i-1) := by
    refine ⟨fun n hn => ?_,by rw [sub_add_cancel]; exact hi.1⟩
    have ht := hi.1 n hn
    omega
  simpa only [sub_add_cancel] using (h.after _ hj (by omega)).1

end Flows.Billiards3D.Section.Polygon
end
