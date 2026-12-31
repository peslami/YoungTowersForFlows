module

public import Flows.Framework.ReturnMaps.PlaqueSection

/-! # Roof estimates on the lifted rectangle -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework
open Tower Past
variable {S X Y ι M : Type*} [MetricSpace Y]
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}

namespace PlaqueSection
variable (D : PlaqueSection P X Y ι)
variable [CompleteSpace Y] [BorelSpace Y] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] [Countable ι]

/-- Positive rate. Nonnegative bounds at steps
zero and one suffice to replace the given rate by a positive one.
If the constant vanishes the rate is immaterial. -/
theorem rate {C α : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ C * α) (n : ℕ) :
    C * α ^ n ≤ C * max α (1/2) ^ n := by
  rcases hc.eq_or_lt with he | hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (nonneg_of_mul_nonneg_right ha hp) (le_max_left _ _) n) hc

/-- Lifted variation. On a stable plaque the
future stays fixed. On an unstable plaque both sequences project
to the same stable coordinate, and the total length is unchanged. -/
theorem variation (y : Y) (x₀ : X) {C α : ℝ} (ha : α < 1)
    (hs : ∀ x v w j, |roofDiff P.f P.τ (D.point (x,v)) (D.point (x,w)) j| ≤ C * α ^ j)
    (hu : ∀ x z v N, 0 < N → (∀ j < N, D.label (D.F^[j] x) = D.label (D.F^[j] z)) →
      ∀ j < D.steps N x, |roofDiff P.f P.τ (D.point (x,v)) (D.point (z,v)) j| ≤
        C * α ^ (D.steps N x - j)) :
    MapSection.Variation (D.symbolic y) C (max α (1/2)) := by
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hs x₀ y y 0)
  have hp : 0 ≤ C * α := by simpa using (abs_nonneg _).trans (hs x₀ y y 1)
  refine ⟨hc,lt_of_lt_of_le (by norm_num) (le_max_right _ _),max_lt ha (by norm_num),?_,?_⟩
  · intro x a b j
    exact (hs x (D.stable.project y a) (D.stable.project y b) j).trans (rate hc hp j)
  · intro x z a N hn h j hj
    rw [D.steps_eq] at hj ⊢
    exact (hu x z (D.stable.project y a) N hn h j hj).trans (rate hc hp _)

/-- Separation of lifted futures. The original
unstable diameter estimate may be given in section steps. -/
theorem injective_labels [MetricSpace X] (y : Y) {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0))
    (hu : ∀ x z N, 0 < N → (∀ j < N, D.label (D.F^[j] x) = D.label (D.F^[j] z)) →
      dist x z ≤ δ (D.steps N x)) :
    Injective (D.symbolic y).labels := by
  intro x z he
  have ht : Tendsto (fun n => D.steps n x) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    rw [← D.steps_eq y]
    exact (D.symbolic y).steps_lower n x
  exact dist_le_zero.mp (ge_of_tendsto (hd.comp ht)
    ((eventually_gt_atTop 0).mono fun n hn => hu x z n hn (fun j _ => congrFun he j)))

end PlaqueSection
end Flows.Framework
