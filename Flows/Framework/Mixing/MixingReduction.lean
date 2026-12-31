module

public import Flows.Framework.Mixing.DensityCorrelation

/-! # Reduction of Hölder mixing to the two plaque estimates -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
variable {f : M → ℝ} {β γ J : ℝ}

/-- Uniform density representations. The
exponent, regularity multiplier, delay rate and integral bound
are fixed before choosing a density. -/
def DensityBounds (T : YoungStructure ψ X Y ι) (μ : Measure M)
    (B : Type v) [MeasurableSpace B] (m : Measure B) (β α C c J : ℝ) : Prop :=
  ∀ (f : M → ℝ) (K : ℝ), 0 < K → HolderControl f β K →
    ∃ U : ProfileFamily B X Y, DensityRepresentation T μ f U m (C*K) α 2 c J

/-- Uniform Lipschitz correlation estimate.
Only the regularity bound grows with the initial density. -/
theorem DensityBounds.rate [IsFiniteMeasure m] (h : DensityBounds T μ B m β α C c J)
    (hc : 0 < c) (hC : 0 < C) (hm : μ univ = 1)
    (hp : LipschitzPlaqueRate T μ α 2 P d) (hd : 0 < d) :
    CorrelationRate ψ μ ℝ β 1 (max P 10 * C * J) (min d c) := by
  intro f g K L hf hg t ht
  rcases hf.nonneg.eq_or_lt with he | hk
  · subst K
    have hz : f = fun _ => 0 := funext fun x => norm_le_zero_iff.mp (hf.bound x)
    simp [hz,correlation]
  obtain ⟨U,hU⟩ := h f K hk hf
  refine (hU.estimate hp hm (mul_pos hC hk) (by norm_num) (lt_min hd hc)
    (min_le_left _ _) (min_le_right _ _) hg ht).trans_eq ?_
  norm_num
  ring

/-- Mixing from plaque decay and density
representations. Both real and complex estimates are uniform
over the two Hölder balls. The exponents may be different. -/
theorem mixing_of_plaques [IsFiniteMeasure m] (V : T.Realization)
    (hp : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α 2 P d)
    (h : ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ α C c J : ℝ,
      0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < c ∧ 0 < J ∧
      DensityBounds T V.phaseMeasure B m β α C c J)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      CorrelationRate ψ V.phaseMeasure ℝ α β P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ α β (4*P) d := by
  let _ := T.phase_borel
  have hm := V.phase_invariant.1
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  obtain ⟨ξ,C,c,J,hx,hx',hC,hc,hJ,hD⟩ := h α ha ha'
  obtain ⟨P,d,hP,hd,hp'⟩ := hp ξ hx hx'
  have he := (hD.rate hc hC hm hp' hd).holder hm (lt_min hd hc) ha hb hb'
  exact ⟨2+max P 10*C*J,β*min d c,by positivity,by positivity,he,he.complex ha hb⟩

end Flows.Framework
