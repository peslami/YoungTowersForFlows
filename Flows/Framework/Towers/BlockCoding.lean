module

public import Flows.Framework.Towers.BlockKernels

/-! # Coding after grouping

The block transformation preserves the future and carries the
joint measure to the grouped extension. The stable limit on the
new past space is obtained by taking a subsequence.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
namespace NaturalExtension
open Topology
variable [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {μ : Measure X} [IsFiniteMeasure μ] {ζ : ℝ} {k : ℕ} (E : NaturalExtension B q F A μ ζ)
    (G : NaturalExtension (B.block F k) (blockWeight B q k) (F^[k]) (blockStrip F A k) μ ζ)

/-- Joint measure. Integrate the kernel identity
against the original future marginal. -/
theorem blocks_joint (hk : 0 < k) :
    MeasurePreserving (fun p => (p.1,blocks k p.2)) E.m G.m := by
  let _ : ProbabilityTheory.IsMarkovKernel E.K := ⟨fun x => ⟨E.normalized x⟩⟩
  let _ : ProbabilityTheory.IsMarkovKernel G.K := ⟨fun x => ⟨G.normalized x⟩⟩
  have hb : Measurable (blocks k (ι := ι)) := (regroup hk).measurable
  have hm : Measurable (fun p : X × (ℕ → ι) => (p.1,blocks k p.2)) :=
    measurable_fst.prodMk (hb.comp measurable_snd)
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs,E.disintegration,G.disintegration,
    Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  exact lintegral_congr fun x =>
    (E.blocks_kernel G hk x).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

/-- Past marginal. Project the joint measure onto
the sequence of blocks. -/
theorem blocks_past (hk : 0 < k) :
    MeasurePreserving (blocks k) E.m.snd G.m.snd := by
  have hb : Measurable (blocks k (ι := ι)) := (regroup hk).measurable
  refine ⟨hb,?_⟩
  rw [Measure.snd,Measure.snd,Measure.map_map hb measurable_snd,← (E.blocks_joint G hk).map_eq,
    Measure.map_map measurable_snd (E.blocks_joint G hk).measurable]
  rfl

omit [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable ι] [Nonempty ι] [IsFiniteMeasure μ] in
/-- Subsequence of prefixes. A block prefix uses
exactly the indicated multiple of the original length. -/
theorem blocks_limit [MetricSpace Y] (hk : 0 < k) {u : ℕ → ι} {y z : Y}
    (h : Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) (F : X → X) :
    Tendsto (fun n => (B.block F k).prefix (pastWord (blocks k u) n) y) atTop (𝓝 z) := by
  simp_rw [prefix_blocks,expand_blocks]
  exact h.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id)

/-- Coding condition. The regrouping equivalence
transfers convergence even if the past coordinate is incomplete. -/
theorem blocks_coding [MetricSpace Y] (hk : 0 < k) {y : Y}
    (h : ∀ᵐ u ∂E.m.snd, ∃ z, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) :
    ∀ᵐ v ∂G.m.snd, ∃ z, Tendsto (fun n => (B.block F k).prefix (pastWord v n) y)
      atTop (𝓝 z) := by
  rw [← (E.blocks_past G hk).map_eq]
  have he : MeasurableEmbedding (blocks k (ι := ι)) := (regroup hk).measurableEmbedding
  apply he.ae_map_iff.mpr
  exact h.mono fun _ ⟨z,hz⟩ => ⟨z,blocks_limit hk hz F⟩

end NaturalExtension
end Flows.Framework
