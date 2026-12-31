module

public import Flows.Framework.Plaques.DensityFormula
public import Flows.Framework.Plaques.RegularDensityBounds

/-! # Uniform profile representations along unstable plaques -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)

/-- Lemma 10.2 (Uniform representations). The label measure and
delay moment are fixed before the choice of density. A measurable
null set of labels can be assigned zero profiles. -/
theorem unstable_representations (ht : T.ExponentialTail) (ha : 0 < α) (ha' : α ≤ T.ζ/2) :
    ∃ C c J : ℝ, 0 < C ∧ 0 < c ∧ 0 < J ∧ V.UnstableRepresentations V.labels α C c J := by
  let _ := T.phase_borel
  obtain ⟨C,hC,hr⟩ := V.regular_levels
  obtain ⟨c,hc,hi⟩ := V.label_moment ht
  let J := ∫ b : B, Real.exp (c * b.1) ∂V.labels
  refine ⟨C,c,max 1 J,hC,hc,lt_max_of_lt_left zero_lt_one,?_⟩
  intro f K hk h
  have hu := V.label_regular (U := V.levelFamily h hk) (hr α ha ha' f K hk h)
  obtain ⟨U,hd,he,hreg⟩ := ProfileFamily.repair (mul_pos hC hk) ha
    (by linarith [T.exponent]) (by norm_num) hu
  refine ⟨U,hreg,?_,?_,?_⟩
  · rw [hd]
    exact hi
  · rw [hd]
    exact le_max_right _ J
  intro L g hg t _
  have hb (p : M) : |g p| ≤ L := by simpa using hg.bound p
  have hf := V.density_formula ht h hk (hg.continuous zero_lt_one).measurable hb t
  refine Eq.trans (integral_congr_ae ?_) (hf.2.1.trans hf.2.2.symm)
  filter_upwards [he] with b hb
  simp only [ProfileFamily.delayed,hd,hb]

/-- Mixing from the plaque estimate.
The exponential tail supplies the entire density representation.
Only decay for regular plaque profiles remains as an analytic input. -/
theorem mixing_of_plaque_rate (ht : T.ExponentialTail)
    (hp : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure ξ 2 P d)
    {β : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      CorrelationRate ψ V.phaseMeasure ℝ α β P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ α β (4*P) d := by
  let _ := V.finite_labels ht
  exact V.mixing_of_regular hp (fun _ => V.unstable_representations ht) ha ha' hb hb'

end
end Realization
end YoungStructure
end Flows.Framework
