module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith

/-! # Coordinate reflections of the plane -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane

/-- Plane.
Use the maximum norm on two real coordinates. -/
abbrev E := ℝ × ℝ

/-- Sign pair.
Record a choice of reflection on each axis. -/
abbrev Sign := Bool × Bool

/-- Identity signs.
Retain both coordinates. -/
def unit : Sign := (false,false)

/-- Reflection on the line.
Choose the sign of a real entry. -/
def mirror (b : Bool) (t : ℝ) := if b then -t else t

/-- Independent reflections.
Apply the two signs coordinatewise. -/
def flip (s : Sign) (v : E) : E := (mirror s.1 v.1,mirror s.2 v.2)

/-- Product of signs.
Compose by exclusive disjunction. -/
def times (s t : Sign) : Sign := (s.1 ^^ t.1,s.2 ^^ t.2)

/-- Involution on the line.
Applying the same sign twice restores the value. -/
@[simp] theorem mirror_mirror (b : Bool) (t : ℝ) : mirror b (mirror b t) = t := by
  cases b <;> simp [mirror]

/-- Involution on the plane.
Apply the line identity twice. -/
@[simp] theorem flip_flip (s : Sign) (v : E) : flip s (flip s v) = v := by
  simp [flip]

/-- Identity action.
Evaluate the identity signs. -/
@[simp] theorem flip_unit (v : E) : flip unit v = v := rfl

/-- Fixed origin.
Both coordinates remain zero. -/
@[simp] theorem flip_zero (s : Sign) : flip s 0 = 0 := by
  ext <;> simp [flip,mirror]

/-- Additivity of reflections.
Distribute each sign over addition. -/
theorem flip_add (s : Sign) (u v : E) : flip s (u+v) = flip s u + flip s v := by
  have h (b : Bool) (x y : ℝ) : mirror b (x+y) = mirror b x + mirror b y := by
    cases b <;> simp [mirror,add_comm]
  exact Prod.ext (h _ _ _) (h _ _ _)

/-- Composition of reflections.
Use the product of the signs. -/
theorem flip_times (s t : Sign) (v : E) :
    flip (times s t) v = flip s (flip t v) := by
  have h (a b : Bool) (x : ℝ) : mirror (a ^^ b) x = mirror a (mirror b x) := by
    cases a <;> cases b <;> simp [mirror]
  exact Prod.ext (h _ _ _) (h _ _ _)

/-- Preservation of the norm.
Preserve both absolute values. -/
theorem norm_flip (s : Sign) (v : E) : ‖flip s v‖ = ‖v‖ := by
  have h (b : Bool) (x : ℝ) : ‖mirror b x‖ = ‖x‖ := by
    cases b <;> simp [mirror]
  simp only [flip,Prod.norm_def,h]

/-- Continuity of reflections.
Use continuity of the coordinate operations. -/
theorem flip_continuous (s : Sign) : Continuous (flip s) := by
  have h (b : Bool) : Continuous (mirror b) := by
    cases b
    · exact continuous_id
    exact continuous_id.neg
  exact ((h _).comp continuous_fst).prodMk ((h _).comp continuous_snd)

/-- Convergence at the origin.
Use continuity and the fixed origin. -/
theorem tendsto_flip (s : Sign) : Tendsto (flip s) (𝓝 0) (𝓝 0) := by
  simpa only [flip_zero] using (flip_continuous s).tendsto 0

/-- Reflection homeomorphism.
Use the same reflection for the inverse. -/
def turn (s : Sign) : E ≃ₜ E where
  toFun := flip s
  invFun := flip s
  left_inv := flip_flip s
  right_inv := flip_flip s
  continuous_toFun := flip_continuous s
  continuous_invFun := flip_continuous s

/-- Determination by a neighborhood.
Test both signs at one point with positive coordinates. -/
theorem sign_eq {s t : Sign} (h : ∀ᶠ v in 𝓝 (0 : E), flip s v = flip t v) : s = t := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  have hm : ((r/2,r/2) : E) ∈ ball (0 : E) r := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_self,Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hc {a b : Bool} (h : mirror a (r/2) = mirror b (r/2)) : a = b := by
    cases a <;> cases b <;> simp [mirror] at * <;> linarith
  exact Prod.ext (hc (congrArg Prod.fst (he hm))) (hc (congrArg Prod.snd (he hm)))

end Flows.Anosov.Plane
