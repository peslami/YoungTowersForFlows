module

public import Flows.Anosov.Visits.VisitsMarginalWeights

/-! # Comparing transverse mass and length -/

@[expose] public section
open Set Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse

variable {I J Q E : Set ℝ} {ν σ : Measure ℝ} {m : Measure (ℝ × ℝ)}
  {F : ℝ × ℝ → ℝ} {a b d : ℝ}

/-- Length bounds.
Compare interval mass to Lebesgue measure with two positive constants. -/
def LengthBounds (σ : Measure ℝ) (J : Set ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E ⊆ J, OrdConnected E → MeasurableSet E →
    c * volume.real E ≤ σ.real E ∧ σ.real E ≤ C * volume.real E

variable [IsFiniteMeasure ν] [IsFiniteMeasure σ]

omit [IsFiniteMeasure σ] in
/-- Comparison on strips.
Use the lower mass bound above a fixed transverse width. -/
theorem length_comparison (mass : Set ℝ → Set ℝ → ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ Q ⊆ I, ∀ E ⊆ J, MeasurableSet Q → MeasurableSet E →
      a * (ν.real Q * σ.real E) ≤ mass Q E ∧ mass Q E ≤ b * (ν.real Q * σ.real E))
    (hv : LengthBounds σ J) (hu : IntervalBounds ν I)
    (hi : IsCompact I) (ho : OrdConnected I) (hn : (interior I).Nonempty)
    (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Q ⊆ I, MeasurableSet Q → ∀ p q : ℝ, Ioo p q ⊆ Q → d ≤ q-p →
      ∀ E ⊆ J, OrdConnected E → MeasurableSet E →
        c * volume.real E ≤ mass Q E ∧ mass Q E ≤ C * volume.real E := by
  obtain ⟨c,C,hc,hC,hv'⟩ := hv
  obtain ⟨k,hk,hk'⟩ := Visits.terminal_mass hu hi ho hn hd
  refine ⟨a*(k*c),max 1 (b*(ν.real I*C)),by positivity,lt_max_of_lt_left zero_lt_one,?_⟩
  intro Q hq hQ p q hpq hw E he ho' hE
  obtain ⟨hm,hM⟩ := h Q hq E he hQ hE
  obtain ⟨hl,hu'⟩ := hv' E he ho' hE
  constructor
  · rw [mul_assoc a,mul_assoc k]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hk' _ hq p q hpq hw) hl
      (by positivity) measureReal_nonneg) ha.le).trans hm
  refine hM.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg))
  rw [mul_assoc b, mul_assoc (ν.real I)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (measureReal_mono hq) hu'
    measureReal_nonneg measureReal_nonneg) hb.le

/-- Vertical strips.
Measure the stable interval by length. -/
theorem vertical_comparison (h : Density m ν σ I J F a b)
    (hv : LengthBounds σ J) (hu : IntervalBounds ν I)
    (hi : IsCompact I) (ho : OrdConnected I) (hn : (interior I).Nonempty)
    (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Q ⊆ I, MeasurableSet Q → ∀ p q : ℝ, Ioo p q ⊆ Q → d ≤ q-p →
      ∀ E ⊆ J, OrdConnected E → MeasurableSet E →
        c * volume.real E ≤ m.real (Q ×ˢ E) ∧ m.real (Q ×ˢ E) ≤ C * volume.real E :=
  length_comparison (fun Q E => m.real (Q ×ˢ E)) h.lower h.upper
    (fun _ hq _ he => h.rectangle hq he) hv hu hi ho hn hd

/-- Horizontal strips.
Exchange the roles of the interval factors. -/
theorem horizontal_comparison (h : Density m ν σ I J F a b)
    (hu : LengthBounds ν I) (hv : IntervalBounds σ J)
    (hj : IsCompact J) (ho : OrdConnected J) (hn : (interior J).Nonempty)
    (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Q ⊆ J, MeasurableSet Q → ∀ p q : ℝ, Ioo p q ⊆ Q → d ≤ q-p →
      ∀ E ⊆ I, OrdConnected E → MeasurableSet E →
        c * volume.real E ≤ m.real (E ×ˢ Q) ∧ m.real (E ×ˢ Q) ≤ C * volume.real E := by
  refine length_comparison (fun Q E => m.real (E ×ˢ Q)) h.lower h.upper ?_ hu hv hj ho hn hd
  intro Q hq E he hQ hE
  rw [mul_comm (σ.real Q)]
  exact h.rectangle he hq hE hQ

end Flows.Anosov.Equilibrium
