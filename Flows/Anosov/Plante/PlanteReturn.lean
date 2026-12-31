module

public import Flows.Anosov.Plante.PlanteLevel

/-! # First return to the integer level -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}
    (G : F.Integral)
variable {s t : ℝ}

/-- Strict increase.
Apply the lower bound on the speed integral. -/
theorem elapsed_strict (p : M) : StrictMono (G.elapsed p) := by
  intro s t h
  linarith [(G.elapsed_bounds p h.le).1]

/-- Surjectivity.
Combine the two directions of growth with continuity. -/
theorem elapsed_surj (p : M) : Function.Surjective (G.elapsed p) := by
  intro u
  have h : Continuous (G.elapsed p) := G.elapsed_continuous.comp (f := fun t : ℝ => (p,t))
    ((continuous_const (y := p)).prodMk continuous_id)
  have hu : -|u| ≤ (0:ℝ) := neg_nonpos.mpr (abs_nonneg _)
  have h₁ := (G.elapsed_bounds p hu).1
  have h₂ := (G.elapsed_bounds p (abs_nonneg u)).1
  rw [G.elapsed_zero] at h₁ h₂
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (hu.trans (abs_nonneg u)) h.continuousOn
    (show u ∈ Icc (G.elapsed p (-|u|)) (G.elapsed p |u|) from
      ⟨by linarith [neg_abs_le u],by linarith [le_abs_self u]⟩)
  exact ⟨t,ht⟩

/-- Inverse time.
Choose the time corresponding to a given increment. -/
def time (p : M) (u : ℝ) := (G.elapsed_surj p u).choose

/-- Prescribed increment.
Evaluate elapsed time at the chosen inverse. -/
theorem time_spec (p : M) (u : ℝ) : G.elapsed p (G.time p u) = u :=
  (G.elapsed_surj p u).choose_spec

/-- Time of zero increment.
Use uniqueness from strict increase. -/
theorem time_zero (p : M) : G.time p 0 = 0 :=
  (G.elapsed_strict p).injective ((G.time_spec p 0).trans (G.elapsed_zero p).symm)

/-- Inverse estimate.
Apply the lower bound for the increment in either order. -/
theorem dist_time (p : M) (u t : ℝ) : dist (G.time p u) t ≤ dist u (G.elapsed p t) := by
  rw [Real.dist_eq,Real.dist_eq]
  apply abs_le.mpr
  rcases le_total (G.time p u) t with h|h
  · have he := (G.elapsed_bounds p h).1
    rw [G.time_spec] at he
    constructor <;> linarith [neg_abs_le (u-G.elapsed p t),abs_nonneg (u-G.elapsed p t)]
  have he := (G.elapsed_bounds p h).1
  rw [G.time_spec] at he
  constructor <;> linarith [le_abs_self (u-G.elapsed p t),abs_nonneg (u-G.elapsed p t)]

/-- Joint continuity of inverse time.
Control the inverse by the discrepancy at the original time. -/
theorem time_continuous : Continuous (Function.uncurry G.time) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,u⟩
  have hc : Continuous (fun z : M × ℝ => dist z.2 (G.elapsed z.1 (G.time p u))) :=
    continuous_snd.dist (G.elapsed_continuous.comp (f := fun z : M × ℝ => (z.1,G.time p u)) (continuous_fst.prodMk continuous_const))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h := hc.continuousAt (x := (p,u)) (gt_mem_nhds
    (show dist u (G.elapsed p (G.time p u)) < ε by rwa [G.time_spec,dist_self]))
  filter_upwards [h] with z hz
  exact (G.dist_time z.1 z.2 (G.time p u)).trans_lt hz

/-- Bounds for a unit increment.
Use both bounds on the speed. -/
theorem time_one (p : M) :
    0 < G.time p 1 ∧ G.time p 1 ∈ Icc (1/G.D) 1 := by
  have ht : 0 < G.time p 1 :=
    (G.elapsed_strict p).lt_iff_lt.mp (by rw [G.elapsed_zero,G.time_spec]; exact zero_lt_one)
  have h := G.elapsed_bounds p ht.le
  rw [G.elapsed_zero,G.time_spec,sub_zero,sub_zero] at h
  exact ⟨ht,(div_le_iff₀ (zero_lt_one.trans_le G.lower)).mpr h.2,h.1⟩

/-- Reparametrized action.
Move by the prescribed real increment. -/
def move (u : ℝ) (p : M) := A.act (G.time p u) p

/-- Identity at zero.
Substitute the inverse time at zero. -/
theorem move_zero (p : M) : G.move 0 p = p := by rw [move,G.time_zero,A.zero]

/-- Composition law.
Use additivity and uniqueness of inverse time. -/
theorem move_add (u v : ℝ) (p : M) : G.move u (G.move v p) = G.move (u+v) p := by
  rw [move,move,move,A.add]
  congr 1
  apply (G.elapsed_strict p).injective
  rw [G.elapsed_add,G.time_spec,G.time_spec,G.time_spec,add_comm]

/-- Continuity of the action.
Compose the original action with inverse time. -/
theorem move_continuous : Continuous (Function.uncurry G.move) :=
  A.joint.comp ((G.time_continuous.comp continuous_swap).prodMk continuous_snd)

/-- Preservation of the integer level.
The elapsed increment is an integer. -/
theorem move_preserves (hx : x ∈ G.level 0) (n : ℤ) : G.move n x ∈ G.level 0 :=
  (G.return_iff hx _).mpr ⟨n,G.time_spec _ _⟩

/-- Integer action.
Restrict the reparametrized action to the section. -/
def moveInt (n : ℤ) (p : G.level 0) : G.level 0 :=
  ⟨G.move n p.val,G.move_preserves p.property n⟩

/-- Continuity on the section.
Restrict the continuous action at a fixed increment. -/
theorem moveInt_continuous (n : ℤ) : Continuous (G.moveInt n) := by
  have h : Continuous (fun p : G.level 0 => G.move n p.val) :=
    G.move_continuous.comp (f := fun p : G.level 0 => ((n:ℝ),p.val))
      (continuous_const.prodMk continuous_subtype_val)
  exact h.subtype_mk (fun p => G.move_preserves p.property n)

/-- First return homeomorphism.
Use the opposite unit increment for the inverse. -/
def firstReturn : (G.level 0) ≃ₜ (G.level 0) where
  toFun := G.moveInt 1
  invFun := G.moveInt (-1)
  left_inv p := Subtype.ext (by simp [moveInt,G.move_add,G.move_zero])
  right_inv p := Subtype.ext (by simp [moveInt,G.move_add,G.move_zero])
  continuous_toFun := G.moveInt_continuous _
  continuous_invFun := G.moveInt_continuous _

/-- Surjectivity of the suspension coordinates.
Remove the fractional part of the current reading. -/
theorem reaches (p : M) : ∃ x ∈ G.level 0, ∃ u ∈ Ico (0:ℝ) 1, G.move u x = p := by
  obtain ⟨i,hi⟩ := F.covers p
  let b := Int.fract (G.f i p)
  have hp : p ∈ G.level b := (G.level_iff hi).mpr ⟨_,Int.self_sub_fract _⟩
  have hx := (G.follows p (G.time p (-b)) b).mpr hp
  rw [G.time_spec,add_neg_cancel] at hx
  exact ⟨G.move (-b) p,hx,b,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    by rw [G.move_add,add_neg_cancel,G.move_zero]⟩

/-- Minimality of the first return.
A positive integral increment is at least one. -/
theorem first (p : G.level 0) :
    (G.firstReturn p).val = A.act (G.time p 1) p ∧
    ∀ t : ℝ, 0 < t → A.act t p ∈ G.level 0 → G.time p 1 ≤ t := by
  refine ⟨by change G.move ((1:ℤ):ℝ) p.val = _; rw [Int.cast_one]; rfl,fun t ht hr => ?_⟩
  obtain ⟨n,hn⟩ := (G.return_iff p.property t).mp hr
  have hp := G.elapsed_strict p.val ht
  rw [G.elapsed_zero,hn] at hp
  have h : (0:ℤ) < n := by exact_mod_cast hp
  apply (G.elapsed_strict p.val).le_iff_le.mp
  rw [G.time_spec,hn]
  exact_mod_cast (show (1:ℤ) ≤ n from h)

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
