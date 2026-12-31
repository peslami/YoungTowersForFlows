import Flows.Billiards3D.Towers.WordBranch

/-! # Metric and measurable estimates for branches -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

variable {v : d.block.J} {x : d.block.I} {w : ReturnWord T}

/-- The forward map on futures is Borel. -/
theorem nextFuture_meas (v : d.block.J) : Measurable (d.nextFuture R v) :=
  ((d.block.revisit_meas R.next_mass.measurable).comp
    (measurable_id.prodMk measurable_const)).fst

/-- The past update is Borel. -/
theorem nextPast_meas (x : d.block.I) : Measurable (d.nextPast R x) :=
  ((d.block.revisit_meas R.next_mass.measurable).comp
    (measurable_const.prodMk measurable_id)).snd

/-- The inverse branch on futures is Borel. -/
theorem inverseFuture_meas (v : d.block.J) (x : d.block.I) :
    Measurable (d.inverseFuture R v x) :=
  ((d.block.revisit_meas R.prev_mass.measurable).comp
    (measurable_id.prodMk measurable_const)).fst

/-- Exponential contraction for a full inverse branch.
The exponent uses every collision in the return word. -/
theorem inverse_bound (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ}
    (h₁ : d.block.Q1 H K) (h₃ : d.block.Spaced k)
    (hx : x ∈ d.strip R v w) (hw : 1 ≤ w.1) (s t : d.block.I) :
    letI := d.futureMetric hγ
    dist (d.inverseFuture R v x s) (d.inverseFuture R v x t) ≤ exp (-γ*w.1)*dist s t := by
  have he (u : d.block.I) := d.inverse_point R h₃ hx hw u
  have hp (u : d.block.I) := d.prev_hit R (he u).1
  simp_rw [fun u => (he u).2] at hp
  exact d.preceding_dist hγ h₁ (le_refl w.1) (hp s) (hp t)

/-- Exponential contraction for the update of pasts. -/
theorem past_bound (hγ : 0 < γ) (h₃ : d.block.Spaced k)
    (hx : x ∈ d.strip R v w) (y y' : d.block.J) :
    letI := d.pastMetric hγ
    dist (d.nextPast R x y) (d.nextPast R x y') ≤ exp (-γ*w.1)*dist y y' := by
  have hp (u : d.block.J) := d.next_hit R (d.strip_hit R h₃ hx u)
  simp_rw [d.product_return R h₃ hx hx] at hp
  exact d.following_dist hγ (hp y) (hp y')

/-- Independence of the inverse from the reference past.
The bijection determines the inverse on the entire future space. -/
theorem inverse_independent (h₃ : d.block.Spaced k) (hx : x ∈ d.strip R v w)
    (hw : 1 ≤ w.1) (v' : d.block.J) (u : d.block.I) :
    d.inverseFuture R v x u = d.inverseFuture R v' x u := by
  have hx' : x ∈ d.strip R v' w := (d.code_independent R h₃ v' v x).trans hx
  obtain ⟨ht,he⟩ := d.inverse_strip R h₃ hx' hw u
  have ht' : d.inverseFuture R v' x u ∈ d.strip R v w :=
    (d.code_independent R h₃ v v' _).trans ht
  have hf : d.nextFuture R v (d.inverseFuture R v' x u) = u :=
    (d.block.common_future R h₃ _ v v').2.trans he
  have hr := d.inverse_after R h₃ hx hw ht'
  rw [hf] at hr
  exact hr

end Flows.Billiards3D.Section.Coded
