import Flows.Billiards3D.Rectangles.DensAgreement
import Flows.Billiards3D.Rectangles.DensScale
import Flows.Billiards3D.Rectangles.DensReorder

/-! # DensTransfer -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

set_option maxHeartbeats 600000 in
/-- Q1 and Q6 follow from the two upper
measure bounds of the exchange estimate(i) and (iii). The rate can be fixed
before choosing the return cutoff. -/
theorem from_exchange_preserve {A B γ δ : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hg : 0 < γ) (hl : γ ≤ lam/3) (hd : γ ≤ δ)
    (he : let m := (flat S).comap d.block.point
          (m.prod m).map exchange ≤ ENNReal.ofReal A • m.prod m)
    (hr : ∀ n : ℕ, let m := (flat S).comap d.block.point
                   ((m.prod m).restrict (d.agreement n)).map exchange ≤
                     ENNReal.ofReal (1+B*exp (-δ*n)) • (m.prod m).restrict (d.agreement n)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
      d.block.Q1 G A ∧ d.block.Q1 G D ∧ d.block.Q6 G γ D := by
  obtain ⟨H,h₁⟩ := d.product_of_exchange hA he
  suffices ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
      d.block.Q1 G A ∧ d.block.Q1 G D ∧ d.block.Q6 G γ D ∧ G =ᵐ[d.block.first.prod d.block.second] H by
    obtain ⟨D,hD,G,hA',hG,h₆,_⟩ := this
    exact ⟨D,hD,G,hA',hG,h₆⟩
  apply d.all_q6_preserve hA h₁ hB hg hl hd
  obtain ⟨_,_,hf,hs,hm,hc,hM,_⟩ := h₁
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one d.horizon]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ((flat S).comap d.block.point) :=
    ⟨by rw [d.block.embedded.comap_apply]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure d.block.first := ⟨by rw [hf]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure d.block.second := ⟨by rw [hs]; exact ENNReal.one_lt_top⟩
  have hp (p) := (inv_pos.mpr (zero_lt_one.trans_le hA)).trans_le (hc p).1
  intro n
  have h := Density.scale (hr n) (flat S d.block.Q)⁻¹
  have hq := Density.quotient_ae (t := B*exp (-δ*n)) (by positivity)
    hm hp (d.measurable_agreement n) (d.exchange_agreement n) hM h
  exact Density.reorder hq

set_option maxHeartbeats 600000 in
/-- Q1 and Q6 follow from the two upper
measure bounds of the exchange estimate(i) and (iii). The rate can be fixed
before choosing the return cutoff. -/
theorem from_exchange {A B γ δ : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hg : 0 < γ) (hl : γ ≤ lam/3) (hd : γ ≤ δ)
    (he : let m := (flat S).comap d.block.point
          (m.prod m).map exchange ≤ ENNReal.ofReal A • m.prod m)
    (hr : ∀ n : ℕ, let m := (flat S).comap d.block.point
                   ((m.prod m).restrict (d.agreement n)).map exchange ≤
                     ENNReal.ofReal (1+B*exp (-δ*n)) • (m.prod m).restrict (d.agreement n)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
      d.block.Q1 G D ∧ d.block.Q6 G γ D := by
  obtain ⟨D,hD,G,_,hG,h₆⟩ := d.from_exchange_preserve hA hB hg hl hd he hr
  exact ⟨D,hD,G,hG,h₆⟩

end Flows.Billiards3D.Section.Coded
