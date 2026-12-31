module

public import Flows.Anosov.Records.RecordsDelay

/-! # The waiting time estimate -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open Filter
variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {C c ρ : ℝ}

/-- For Lemma 15.1. Exponential tail for the delay.
Apply the negative exponential integral bound to the normalized record. -/
theorem Record.waiting (hr : Record h n Q)
    (hd : ∀ i ≤ n, ∀ x ∈ Q, ∀ y ∈ Q, h i x - h i y ≤ D)
    (hc : ∀ x ∈ Q, ∀ i, x ∈ cell i x) (hp : 0 ≤ ρ) (hc' : 0 < c)
    (hq : ∀ᵐ x ∂ν, x ∈ Q)
    (hi : ∀ k : ℕ, Integrable (fun x => exp (-ρ * (h (n+k) x - h n x))) ν)
    (hb : ∀ k : ℕ, (∫ x, exp (-ρ * (h (n+k) x - h n x)) ∂ν) ≤ C * exp (-(c*k))) :
    (∀ᵐ x ∂ν, Hit h cell n x (delay h cell n x) ∧
      ∀ j, j < delay h cell n x ↔ Late h cell n j x) ∧
    ∀ k : ℕ, ν.real {x | k < delay h cell n x} ≤ exp (ρ*(2*D)) * C * exp (-(c*k)) := by
  have ht (k : ℕ) := hr.tail hd hc hp (hi k) (hb k)
  have he := ae_hit hc' ht
  constructor
  · filter_upwards [he,hq] with x hx hx'
    exact delay_spec (hx hx')
  intro k
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans (ht k)
  filter_upwards [he,hq] with x hx hx' hk
  exact ⟨hx',((delay_spec (hx hx')).2 k).mp hk⟩

end Flows.Anosov.Records
