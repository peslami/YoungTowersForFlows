module

public import Flows.Anosov.Plante.PlantePlaneStep
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Consistency of dyadic subdivisions -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X] (D : Centered X)
    {p q : Frame X} {u v : E} {m n : ℕ}

/-- Dyadic increment.
Scale a displacement by a negative power of two. -/
def part (n : ℕ) (u : E) := ((1/2 : ℝ)^n) • u

/-- Bisection.
Recombine the two half increments. -/
theorem double (n : ℕ) (u : E) : part (n+1) u + part (n+1) u = part n u := by
  unfold part
  rw [← add_smul,pow_succ,← mul_add,show (1/2:ℝ)+1/2 = 1 by norm_num,mul_one]

/-- Addition of dyadic increments.
Distribute scalar multiplication. -/
theorem part_add (n : ℕ) (u v : E) : part n (u+v) = part n u + part n v :=
  smul_add _ _ _

/-- Persistence of the radius condition.
A half step remains inside the ball. -/
theorem smaller (h : part n u ∈ ball 0 D.r) : part (n+1) u ∈ ball 0 D.r := by
  have he : part (n+1) u = (1/2:ℝ) • part n u := by
    rw [part,part,pow_succ',mul_smul]
  rw [he,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  rw [mem_ball,dist_zero_right] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans_lt h

/-- Small increments.
The dyadic factors converge to zero. -/
theorem small (u : E) : ∀ᶠ n in atTop, part n u ∈ ball 0 D.r := by
  have ht : Tendsto (fun n => part n u) atTop (𝓝 0) := by
    simpa only [zero_smul,part] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).smul_const u
  exact ht (ball_mem_nhds _ D.pos)

/-- Subdivided translation.
Iterate equal short steps along the segment. -/
def subdivide (n : ℕ) (u : E) := (D.step (part n u))^[2^n]

/-- One refinement.
Replace each step by two half steps. -/
theorem refine_once (h : part n u ∈ ball 0 D.r) :
    D.subdivide (n+1) u = D.subdivide n u := by
  have hh := D.smaller h
  have he : (D.step (part (n+1) u))^[2] = D.step (part n u) := by
    funext p
    exact (D.step_add p hh hh (by rwa [double])).symm.trans
      (congrArg (fun z => D.step z p) (double n u))
  rw [subdivide,pow_succ',Function.iterate_mul,he,subdivide]

/-- Stability under refinement.
Iterate the one-step refinement identity. -/
theorem stabilize (h : part n u ∈ ball 0 D.r) (hm : n ≤ m) :
    D.subdivide m u = D.subdivide n u := by
  have hh (k : ℕ) (hk : n ≤ k) : part k u ∈ ball 0 D.r := by
    induction k,hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact D.smaller ih
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (D.refine_once (hh _ hk)).trans ih

/-- Arbitrary translation.
Choose any sufficiently fine subdivision. -/
def move (u : E) := D.subdivide (D.small u).exists.choose u

/-- Choice independence.
Compare subdivisions at a common refinement. -/
theorem move_eq (h : part n u ∈ ball 0 D.r) : D.move u = D.subdivide n u := by
  let k := (D.small u).exists.choose
  exact (D.stabilize (D.small u).exists.choose_spec (le_max_left k n)).symm.trans
    (D.stabilize h (le_max_right k n))

/-- Short displacement.
Use the original segment without subdivision. -/
theorem short (h : u ∈ ball 0 D.r) : D.move u = D.step u := by
  rw [D.move_eq (n := 0) (u := u) (by simpa [part] using h),subdivide]
  simp [part]

end Flows.Anosov.Plane.Centered
