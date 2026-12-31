module

public import Flows.Framework.Towers.YoungIterate
public import Flows.Framework.Towers.Realization

/-! # Changing the symbolic coordinates under a roof

Projection is unchanged when a measure-preserving map identifies
the roofs and the projected orbits almost everywhere.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}

/-- Projection through a factor. Compute the
normalization and all time sections on the original space. -/
theorem Tower.projected_factor {P Q M : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableSpace M] {m : Measure P} {v : Measure Q} {f : P → Q}
    {r : P → ℝ} {s : Q → ℝ} {a : P → ℝ → M} {b : Q → ℝ → M}
    (hf : MeasurePreserving f m v) (hr : Measurable r) (hs : Measurable s)
    (ha : Measurable (uncurry a)) (hb : Measurable (uncurry b))
    (ht : ∀ᵐ p ∂m, s (f p) = r p) (ho : ∀ᵐ p ∂m, b (f p) = a p) :
    (lift v s).map (uncurry b) = (lift m r).map (uncurry a) := by
  apply Measure.ext
  intro S hS
  rw [projected v hs hb hS,projected m hr ha hS,← hf.map_eq,
    lintegral_map hs.ennreal_ofReal hf.measurable,
    lintegral_map (measurable_duration hb hS hs) hf.measurable]
  congr 1
  · exact congrArg Inv.inv (lintegral_congr_ae (ht.mono fun p h => congrArg ENNReal.ofReal h))
  · apply lintegral_congr_ae
    filter_upwards [ht,ho] with p h e
    rw [duration,duration,h,e]

namespace NaturalExtension
open Topology
variable [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {μ : Measure X} [IsFiniteMeasure μ] {ζ : ℝ} {k : ℕ} (E : NaturalExtension B q F A μ ζ)
    (G : NaturalExtension (B.block F k) (blockWeight B q k) (F^[k]) (blockStrip F A k) μ ζ)

/-- Decoder agreement. The decoder of any grouped
realization agrees almost everywhere with the original limit. -/
theorem decoder_blocks [MetricSpace Y] (hk : 0 < k)
    {π : (ℕ → ι) → Y} {ρ : (ℕ → Fin k → ι) → Y} {y : Y}
    (hπ : ∀ᵐ u ∂E.m.snd, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 (π u)))
    (hρ : ∀ᵐ v ∂G.m.snd, Tendsto (fun n => (B.block F k).prefix (pastWord v n) y)
      atTop (𝓝 (ρ v))) :
    ∀ᵐ p ∂E.m, ρ (blocks k p.2) = π p.2 := by
  have hm : MeasurePreserving Prod.snd E.m E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hπ,
    ((E.blocks_past G hk).comp hm).quasiMeasurePreserving.ae hρ] with p h e
  exact tendsto_nhds_unique e (blocks_limit hk h F)

end NaturalExtension
end Flows.Framework
