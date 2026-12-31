module

public import Flows.Anosov.Plante.PlanteDensePeriods
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.Sequences

/-! # Approximating clock transitions by integers -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante

/-- Rounding error.
Subtract the nearest integer after a common scaling. -/
def remainder (d a : ℝ) : ℝ := d*a - round (d*a)

/-- Simultaneous approximation.
Use the differences of two members of a convergent subsequence of fractional parts. -/
theorem approximate {S : Set ℝ} (hs : S.Finite) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, B < d ∧ ∀ a ∈ S, |remainder d a| < ε := by
  let := hs.fintype
  let f : ℕ → S → ℝ := fun n a => Int.fract (n*(a:ℝ))
  have h : ∀ n, f n ∈ Icc (0 : S → ℝ) 1 :=
    fun _ => ⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩
  obtain ⟨g,_,u,hu,hg⟩ := isCompact_Icc.tendsto_subseq h
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg _ (half_pos he))
  obtain ⟨n,hn⟩ := exists_nat_gt (B+u k)
  let m := max n k
  have hm : (n:ℝ) ≤ u m := by exact_mod_cast (le_max_left n k).trans (hu.id_le m)
  have ht : dist (f (u m)) (f (u k)) < ε := by
    refine (dist_triangle_right _ _ g).trans_lt ?_
    exact (add_lt_add (hk _ (le_max_right n k)) (hk _ le_rfl)).trans_eq (add_halves ε)
  refine ⟨(u m:ℝ) - u k,by linarith,fun a ha => ?_⟩
  have h₁ := (dist_le_pi_dist (f (u m)) (f (u k)) ⟨a,ha⟩).trans_lt ht
  rw [Real.dist_eq] at h₁
  apply lt_of_le_of_lt (round_le _ (⌊(u m:ℝ)*a⌋-⌊(u k:ℝ)*a⌋))
  simpa only [Int.cast_sub,sub_mul,f,Int.fract,sub_sub_sub_comm] using h₁

/-- Additivity of the error.
An integer of absolute value less than one vanishes. -/
theorem remainder_add {d a b c : ℝ} (hc : a+b=c)
    (h₁ : |remainder d a| < 1/4) (h₂ : |remainder d b| < 1/4)
    (h₃ : |remainder d c| < 1/4) :
    remainder d a + remainder d b = remainder d c := by
  let k := round (d*a) + round (d*b) - round (d*c)
  have h : (k:ℝ) = remainder d c - (remainder d a + remainder d b) := by
    simp only [k,remainder,Int.cast_add,Int.cast_sub,← hc]
    ring
  rw [abs_lt] at h₁ h₂ h₃
  have h' : |(k:ℝ)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h₀ : |k| < 1 := by exact_mod_cast h'
  have hz : k = 0 := by rw [abs_lt] at h₀; omega
  rw [hz,Int.cast_zero] at h
  exact (sub_eq_zero.mp h.symm).symm


variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι) {d : ℝ} {i j k : ι} {x : M}

/-- Accuracy of a scale.
Bound the rounding error on every overlap. -/
def ClockAtlas.Accurate (d : ℝ) := ∀ i j, ∀ x ∈ F.U i, x ∈ F.U j → |remainder d (F.jump i j x)| < 1/4

/-- Choice of scale.
The total set of transition values is finite. -/
theorem ClockAtlas.accurate [Finite ι] (B : ℝ) : ∃ d : ℝ, B < d ∧ F.Accurate d := by
  have hs := finite_iUnion fun i => finite_iUnion fun j => F.finite_jumps i j
  obtain ⟨d,hd,h⟩ := approximate hs B (show (0:ℝ)<1/4 by norm_num)
  exact ⟨d,hd,fun i j x hi hj => h _ (mem_iUnion₂.mpr ⟨i,j,x,⟨hi,hj⟩,rfl⟩)⟩

variable {F} in
/-- Triple overlaps.
The rounding errors satisfy the same addition identity as the clock differences. -/
theorem ClockAtlas.Accurate.add (h : F.Accurate d) (hi : x ∈ F.U i) (hj : x ∈ F.U j) (hk : x ∈ F.U k) :
    remainder d (F.jump i j x) + remainder d (F.jump j k x) = remainder d (F.jump i k x) :=
  remainder_add (by unfold ClockAtlas.jump; ring) (h _ _ x hi hj) (h _ _ x hj hk) (h _ _ x hi hk)


end Flows.Anosov.Flow.Plante
