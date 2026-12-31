module

public import Flows.Anosov.Pressure.PlaqueFamilyRate

/-! # The geometric normalization from the critical covering exponent -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}
open Normal
open scoped ENNReal
variable {P Q : ℝ}

/-- Order of the two covering exponents.
On the same Borel set, finite mass at one exponent rules out
positive mass at any strictly larger exponent. -/
theorem leaf_pressure_le (ha : 0 < a) {Z : Set ℝ} (hz : MeasurableSet Z)
    (hp : D.leafMeasure ha φ P r Z ≠ ⊤)
    (hq : 0 < D.leafMeasure ha φ Q r Z) : Q ≤ P := by
  by_contra! h
  have hb (u : ℝ) : D.leafMeasure ha φ Q r Z ≤
      ENNReal.ofReal (exp u) * D.leafMeasure ha φ P r Z := by
    rw [D.measure_eq ha hz,D.measure_eq ha hz]
    suffices hh : (D.family φ Q r).value (id '' Z) ≤
        ENNReal.ofReal (exp u) * (D.family φ P r).value Z by simpa using hh
    apply TimedCover.image_le
    intro T
    refine ⟨max T (-u/(Q-P)),?_⟩
    intro i hi _
    refine ⟨i,(le_max_left _ _).trans hi,?_,?_⟩
    · rw [image_id]
      exact inter_subset_left
    have hh : -u ≤ i.2 * (Q-P) :=
      (div_le_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans hi)
    simp only [family,logCost]
    linarith only [hh]
  have ht := ENNReal.Tendsto.mul_const (b := D.leafMeasure ha φ P r Z)
    (ENNReal.tendsto_ofReal tendsto_exp_atBot) (Or.inr hp)
  rw [ENNReal.ofReal_zero,zero_mul] at ht
  exact hq.not_ge (ge_of_tendsto ht (Eventually.of_forall hb))

/-- Zero growth rate of the geometric potential.
The geometric covering measure is comparable to length at exponent zero.
The normalized packing bounds give a second finite positive mass
on the same interval at exponent P. -/
theorem Normalized.geometric_zero (ha : 0 < a)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) (hr : 0 < r)
    (h : Normalized {D : LeafDistance A ℝ a | D.UnitLine} (potential A) P r) :
    P = 0 := by
  obtain ⟨D,hD⟩ := lines_nonempty A he
  obtain ⟨α,K,hα,hf⟩ := potential_holder A
  obtain ⟨B,c,hB,hc,hu,hl⟩ := h
  rw [show r/8 = r/4/2 by ring] at hl
  obtain ⟨l,L,hl',hL,hm⟩ := packing_masses (translated_lines he) ha hr (by positivity)
    hf hα.1 hB hc hu hl
  let Z := ball (0:ℝ) (r/4)
  have hz : MeasurableSet Z := measurableSet_ball
  have hp : 0 < D.leafMeasure ha (potential A) P r Z := hl'.trans_le (hm D hD 0).1
  have hp' : D.leafMeasure ha (potential A) P r Z ≠ ⊤ :=
    ne_top_of_le_ne_top hL ((measure_mono (ball_subset_ball (by linarith : r/4 ≤ r))).trans
      (hm D hD 0).2)
  obtain ⟨b,H,hb,_,hg⟩ := geometric_length A ha hr
  obtain ⟨h₁,h₂⟩ := hg D (UnitLine.arc hD ha) Z hz
  rw [show volume Z = ENNReal.ofReal (2*(r/4)) from Real.volume_ball _ _] at h₁ h₂
  have hq := lt_of_lt_of_le (by positivity) h₁
  have hq' := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) h₂
  exact le_antisymm (leaf_pressure_le ha hz hq' hp) (leaf_pressure_le ha hz hp' hq)

end Flows.Anosov.Flow.LeafDistance
