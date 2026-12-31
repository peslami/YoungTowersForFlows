import Flows.Billiards3D.Visits.VisitLift

/-! # VisitScale -/

open Billiard3D Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {δ D β A P B : ℝ}
    {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- Choose a fixed fraction of the word length. The
exponential decay of the initial distance then pays for the full
multiplier and the square of the minimum clearance. -/
theorem fraction (hβ : 0 < β) (hp : 0 < P) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let m := ⌊c*n⌋₊
      B * P^m * exp (-(n:ℝ)) < exp (-β*((m:ℝ)+1))^2 := by
  let K := |log P| + 2*β
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(2*K)⁻¹,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*(log B+2*β)))] with n hn
  let m := ⌊(2*K)⁻¹*(n:ℝ)⌋₊
  have hm : (m:ℝ) ≤ (2*K)⁻¹*(n:ℝ) := Nat.floor_le (by positivity)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at hm
  have hz : (m:ℝ)*log P ≤ (m:ℝ)*|log P| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  change B * P^m * exp (-(n:ℝ)) < exp (-β*((m:ℝ)+1))^2
  rw [← exp_log hb,← exp_log hp,← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,
    exp_lt_exp]
  norm_num
  unfold K at hm
  linarith only [hm,hz,hn]

/-- Pass from an interval of integers to the real cutoff
in the statement of (Q5). -/
theorem real_interval {c : ℝ} (n : ℕ) :
    {i : ℤ | |(i:ℝ)| ≤ c*n} ⊆ Icc (-(⌊c*n⌋₊:ℤ)) (⌊c*n⌋₊:ℤ) := by
  intro i hi
  have he : (i.natAbs:ℝ) ≤ c*n := by
    rw [← Int.cast_natCast i.natAbs,Int.natCast_natAbs,Int.cast_abs]
    exact hi
  have hm := Nat.le_floor he
  rw [mem_Icc]
  omega

end Flows.Billiards3D.Section.Orbit
