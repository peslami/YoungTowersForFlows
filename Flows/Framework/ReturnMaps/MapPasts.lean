module

public import Flows.Framework.ReturnMaps.MapBlocks
public import Flows.Framework.Criteria.SymbolicMetric
public import Flows.Framework.Towers.BlockStructure

/-! # Coding on the entire space of pasts -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
open scoped ENNReal
variable [Countable ι] [MeasurableSingletonClass ι]
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
open Topology
open UniformSpace

/-- Past coordinate. Every sequence is retained. -/
theorem past_coordinate : BorelCoordinate (ℕ → ι) := by
  let _ : BorelSpace ι := ⟨by
    exact le_antisymm (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (fun s _ => s.to_countable.measurableSet)⟩
  refine ⟨inferInstance,inferInstance,?_,PiNat.dist_le_one⟩
  let _ : MeasurableSpace (Completion (ℕ → ι)) := borel _
  let _ : BorelSpace (Completion (ℕ → ι)) := ⟨rfl⟩
  exact ((Completion.continuous_coe (ℕ → ι)).measurable.measurableEmbedding
    (Completion.coe_injective _)).measurableSet_range

/-- Identity coding. Finite prefixes converge to
the prescribed past from every starting past. -/
theorem past_limit (H : Alignment D.rectangle) (a v : ℕ → ι) :
    Tendsto (fun n => (branches H).prefix (pastWord a n) v) atTop (𝓝 a) := by
  have s : StableContraction (branches H) (1/2) :=
    ⟨by norm_num,by norm_num,PiNat.dist_le_one,prepend_contract⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one s.nonneg s.strict) (fun _ => dist_nonneg) ?_
  intro n
  have he : a = (branches H).prefix (pastWord a n) (tail^[n] a) :=
    prefix_projection (B := branches H) id id tail (fun _ _ => rfl)
      (fun b => by funext j; cases j <;> rfl) n a
  have h := s.bound (pastWord a n) v (tail^[n] a)
  rw [← he] at h
  simpa [pastWord] using h

end MapSection
end Flows.Framework
