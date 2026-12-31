import Flows.Billiards3D.Visits.VisitModulus
import Flows.Billiards3D.Towers.JoinWordMetric
import Flows.Billiards3D.Exchange.SwapAgreement

/-! # Metric on futures of the tested rectangle -/

open Set Real Billiard3D
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ : ℝ} {n₀ N : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Literal future. -/
def future (x : d.block.I) : ℕ → Polygon.Label T := (show futures z β n₀ N from x).val

/-- Future injective. -/
theorem future_injective : Function.Injective d.future := fun _ _ h => Subtype.ext h

/-- The distance on futures with exponent γ. -/
@[instance_reducible]
def futureMetric (hγ : 0 < γ) : MetricSpace d.block.I :=
  MetricSpace.induced d.future d.future_injective (Word.metric _ hγ)

/-- The original measurable space and compactness. -/
theorem future_borel (hγ : 0 < γ) :
    letI := d.futureMetric hγ
    BorelSpace d.block.I := by
  let := d.futureMetric hγ
  exact ⟨rfl⟩

/-- Future compact. -/
theorem future_compact (hγ : 0 < γ) :
    letI := d.futureMetric hγ
    CompactSpace d.block.I := by
  let := d.futureMetric hγ
  exact isCompact_iff_compactSpace.mp (compact_halves d.horizon d.exponent z n₀ N).1

/-- Future bounded. -/
theorem future_bounded (hγ : 0 < γ) :
    letI := d.futureMetric hγ
    TotallyBounded (univ : Set d.block.I) := by
  let := d.futureMetric hγ
  have := d.future_compact hγ
  exact isCompact_univ.totallyBounded

/-- Distance determined by the maximal agreement interval.
The same largest index works with every choice of past. -/
theorem distance_depth (hγ : 0 < γ) (x x' : d.block.I) (hne : x ≠ x') (y : d.block.J) :
    letI := d.futureMetric hγ
    ∃ n : ℕ, dist x x' = exp (-γ*n) ∧ ∀ v : d.block.J, ∀ m : ℕ,
      Agree (d.block.orbitAt (x,v)) (d.block.orbitAt (x',v)) (Icc 0 m) ↔ m ≤ n := by
  let := d.futureMetric hγ
  have hd : d.future x ≠ d.future x' := fun he => hne (d.future_injective he)
  let i := PiNat.firstDiff (d.future x) (d.future x')
  have hh : d.future x i ≠ d.future x' i := PiNat.apply_firstDiff_ne hd
  have hi : i ≠ 0 := by
    intro h
    rw [h] at hh
    exact hh ((d.forwardPairs_iff 0 (x,y) (x',y)).mp (by rw [d.forwardPairs_zero]; trivial)
      0 le_rfl)
  refine ⟨i-1,?_,?_⟩
  · exact ite_eq_right hd
  intro v m
  change ((x,v),(x',v)) ∈ d.forwardPairs m ↔ _
  rw [d.forwardPairs_iff]
  constructor
  · intro ha
    have h : ¬ i ≤ m := fun e => hh (ha i e)
    omega
  intro hm j hj
  exact PiNat.apply_eq_of_lt_firstDiff (show j < i by omega)

/-- All three pointwise Q6 bounds in the future distance. -/
theorem metric_q6 (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ} {K : ℝ}
    (hq : d.block.Q6 H γ K) (hp : ∀ p, 0 < H p) :
    letI := d.futureMetric hγ
    ∀ x x' : d.block.I, ∀ y v : d.block.J,
      dist (d.block.point (x,y)) (d.block.point (x',y)) ≤ K*dist x x' ∧
      |d.block.a x y v - d.block.a x' y v| ≤ K*dist x x' ∧
      |H (x,y) * H (x',v) / (H (x,v) * H (x',y)) - 1| ≤ K*dist x x' := by
  let := d.futureMetric hγ
  intro x x' y v
  by_cases he : x = x'
  · subst x'
    rw [mul_comm (H (x,y)),div_self (mul_pos (hp _) (hp _)).ne']
    simp
  obtain ⟨n,hn,ha⟩ := d.distance_depth hγ x x' he y
  rw [hn]
  exact hq x x' n ⟨y,(ha y n).mpr le_rfl⟩ y v

end Flows.Billiards3D.Section.Coded
