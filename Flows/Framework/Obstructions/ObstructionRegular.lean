module

public import Flows.Framework.Obstructions.ObstructionQuotient
public import Flows.Framework.Obstructions.ObstructionFrequency
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Analytic families at simultaneous return frequencies -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology Uniformity
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section

variable {U : Set ℂ} {f g : Option ℕ → ℂ → ℂ}

/-- Analytic family with a limit.
The index none is the limiting function. The argument
may vary along with the index. -/
structure Regular (U : Set ℂ) (f : Option ℕ → ℂ → ℂ) : Prop where
  diff : ∀ i, DifferentiableOn ℂ (f i) U
  joint : ∀ z ∈ U, Tendsto (fun p : ℕ × ℂ => f (some p.1) p.2)
    (atTop ×ˢ 𝓝 z) (𝓝 (f none z))

namespace Regular

/-- Fixed analytic function. -/
theorem fixed (ho : IsOpen U) {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) :
    Regular U (fun _ => a) :=
  ⟨fun _ => ha,fun _ hz => ((ha.continuousOn.continuousAt (ho.mem_nhds hz))).tendsto.comp
    tendsto_snd⟩

/-- Constants. -/
theorem const (U : Set ℂ) (a : ℂ) : Regular U (fun _ _ => a) :=
  ⟨fun _ => differentiableOn_const _,fun _ _ => tendsto_const_nhds⟩

/-- Sum. -/
theorem add (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun n z => f n z + g n z) :=
  ⟨fun i => (hf.diff i).add (hg.diff i),fun z hz => (hf.joint z hz).add (hg.joint z hz)⟩

/-- Difference. -/
theorem sub (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun n z => f n z - g n z) :=
  ⟨fun i => (hf.diff i).sub (hg.diff i),fun z hz => (hf.joint z hz).sub (hg.joint z hz)⟩

/-- Product. -/
theorem mul (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun n z => f n z * g n z) :=
  ⟨fun i => (hf.diff i).mul (hg.diff i),fun z hz => (hf.joint z hz).mul (hg.joint z hz)⟩

/-- Summable families.
The same majorant controls complex differentiability
and passage to the limit in the index. -/
theorem sum {J : Type*} {a : J → ℝ} {F : J → Option ℕ → ℂ → ℂ}
    (ho : IsOpen U) (ha : Summable a) (h : ∀ j, Regular U (F j))
    (hb : ∀ j n z, z ∈ U → ‖F j n z‖ ≤ a j) :
    Regular U (fun n z => ∑' j, F j n z) := by
  refine ⟨fun n => Complex.differentiableOn_tsum_of_summable_norm ha
    (fun j => (h j).diff n) ho (fun j => hb j n),fun z hz => ?_⟩
  apply tendsto_tsum_of_dominated_convergence (f := fun p : ℕ × ℂ => fun j => F j (some p.1) p.2)
    ha (fun j => (h j).joint z hz)
  filter_upwards [tendsto_snd.eventually (ho.eventually_mem hz)] with p hp j
  exact hb j _ _ hp

/-- Local uniform convergence.
The limiting function is continuous on the open domain. -/
theorem uniform (ho : IsOpen U) (hf : Regular U f) :
    TendstoLocallyUniformlyOn (fun n => f (some n)) (f none) atTop U := by
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hc := ((hf.diff none).continuousOn.continuousAt (ho.mem_nhds hz)).tendsto
  exact ((hc.comp tendsto_snd).prodMk_nhds (hf.joint z hz)).mono_right (nhds_le_uniformity _)

end Regular
end
end Flows.Framework.YoungStructure.Obstruction
