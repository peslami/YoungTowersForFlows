import Flows.Billiards3D.Towers.WordBounds

/-! # Restriction of inverse branches to the support of the first marginal -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Continuity of the inverse at each past.
For this step the unit Lipschitz bound suffices. -/
theorem prev_continuous (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ}
    (h₁ : d.block.Q1 H K) (h₃ : d.block.Spaced k) (y : d.block.J) :
    letI := d.futureMetric hγ
    Continuous (fun x => (d.block.revisit R.prev (x,y)).1) := by
  let := d.futureMetric hγ
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  obtain ⟨hn,he⟩ := d.block.common_past R h₃ y x x'
  have hp := d.block.previous_return R (x,y)
  have hq := d.block.previous_return R (x',y)
  rw [← hn] at hq
  have h := d.preceding_dist hγ h₁ (Nat.zero_le (d.block.hit R.prev (x,y)))
    (u := (d.block.revisit R.prev (x,y)).1) (u' := (d.block.revisit R.prev (x',y)).1)
    (v := (d.block.revisit R.prev (x,y)).2) hp (by rw [he]; exact hq)
  simpa using h

/-- Reference point for a positive strip.
Invariance of the induced map selects a returned past for which the
predecessor belongs to the support at every supported future. -/
theorem select (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ}
    (h₁ : d.block.Q1 H K) (hK : 0 < K) (h₃ : d.block.Spaced k)
    (v : d.block.J) (w : ReturnWord T) (hw : 0 < d.block.first (d.strip R v w)) :
    letI := d.futureMetric hγ
    1 ≤ w.1 ∧ ∃ x ∈ d.strip R v w,
      MapsTo (d.inverseFuture R v x) d.block.first.support d.block.first.support := by
  let := d.futureMetric hγ
  have := d.future_compact hγ
  obtain ⟨D,_,hd,hD⟩ := d.block.full_predecessor R d.horizon h₁ hK h₃
    (fun y _ => d.prev_continuous R hγ h₁ h₃ y)
  have ha : ∀ᵐ p ∂d.block.mass, p.2 ∈ D := ae_of_ae_map measurable_snd.aemeasurable hd
  have hb := (d.block.revisit_preserves d.horizon R.next_mass).quasiMeasurePreserving.ae ha
  have hn := d.block.hit_positive d.horizon R.next_mass
  rw [Block.first,Measure.map_apply measurable_fst (d.strip_meas R v w)] at hw
  obtain ⟨⟨x,y⟩,hx,hh,hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hw.ne'
    (ae_restrict_of_ae (hn.and hb))
  change x ∈ d.strip R v w at hx
  have hw' := hh.trans_eq (d.strip_hit R h₃ hx y)
  refine ⟨hw',x,hx,?_⟩
  intro t ht
  rw [d.inverse_independent R h₃ hx hw' y t]
  exact (hD _ hy).2 t ht

end Flows.Billiards3D.Section.Coded
