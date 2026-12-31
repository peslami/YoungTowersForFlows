module

public import Flows.Framework.Recovery.PieceObservation

/-! # Recovery identity from convergence of plaque means -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U : ℕ → (ℕ → ι) → ℝ → ℝ} {A B C c q : ℝ}

/-- Grouped recovery profiles.
Use the same family at every time and for every test. -/
def groupedProfiles (A B q : ℝ) (U : ℕ → (ℕ → ι) → ℝ → ℝ) (k e : ℕ) (y : ℕ → ι) :=
  V.recovered y (groupedHeight A B q U k e y)

/-- Recovery identity from plaque means.
At each fixed time and bounded measurable test, the initial
term represents the first mean and subsequent terms represent
successive differences. Convergence of the means identifies
the sum after localization and regrouping. -/
theorem grouped_identity (h : PieceData V.E.m.snd U A B C c q)
    {I : ℝ → (M → ℝ) → ℝ}
    (ht : ∀ (t : ℝ) (g : M → ℝ) (L : ℝ), Measurable g → (∀ x, |g x| ≤ L) →
      ∃ m : ℕ → ℝ, V.pastObservation (U 0) t g = m 0 ∧
        (∀ j, V.pastObservation (U (j+1)) t g = m (j+1) - m j) ∧
        Tendsto m atTop (𝓝 (I t g))) :
    Identity V.E.m.snd (V.groupedProfiles A B q U) ψ T.u T.ν I := by
  intro t g L hg hb
  have he := V.grouped_observation h t hg hb
  refine ⟨fun k e _ => (he k e).1,?_⟩
  obtain ⟨m,h₀,h₁,hm⟩ := ht t g L hg hb
  obtain ⟨D,hd,hf⟩ := V.piece_observation h t hg hb
  have hi (j : ℕ) := V.past_partition (h.measurable j) (h.integrable j)
    (show 0 ≤ B*((⌈A*q⌉₊ : ℝ)+j) from mul_nonneg h.params.radius.le (by positivity)) t hg hb
  have hzero := hi 0
  rw [h₀] at hzero
  have hsucc (j : ℕ) := hi (j+1)
  have hs := h.params.telescope h.scale h.estimates hd hf hzero
    (fun j => by rw [← h₁]; exact hsucc j) hm
  exact hs.congr_fun fun k => Finset.sum_congr rfl fun e _ => (he k e).2

end
end Flows.Framework.YoungStructure.Realization
