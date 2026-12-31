module

public import Flows.Anosov.Plante.PlanteWeights
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Correcting the clocks on each patch -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}

/-- Regularity of the primitive clock.
Use differentiability in adapted coordinates. -/
theorem clock_smooth (hi : x ∈ F.U i) :
    ContMDiffAt I₃ I₁ 1 (F.box i).clock x := by
  let G := F.box i
  have hs : x ∈ G.box.source := (F.source hi).1
  have hp := G.adapted.2.1.contMDiffAt (G.box.open_source.mem_nhds hs)
  have hf : ContDiffAt ℝ 1 (fun z : Coordinates => z.2 + G.H z.1) (G.box x) :=
    contDiffAt_snd.add ((G.smooth.contDiffAt
      (G.opened.mem_nhds (G.covers _ (G.box.map_source hs)))).comp _ contDiffAt_fst)
  exact hf.contMDiffAt.comp x hp

section
variable [Fintype ι] (w : F.Weights)

/-- Corrected clock.
Combine the scaled reading with the weighted rounding errors. -/
def Weights.adjusted (d : ℝ) (i : ι) (x : M) :=
  d * (F.box i).clock x + ∑ k, w.fn k x * remainder d (F.jump i k x)

/-- Vanishing outside a patch.
The supports lie in their corresponding patches. -/
theorem Weights.inactive (hk : x ∉ F.U k) : w.fn k x = 0 := by
  by_contra h
  exact hk (w.support k (subset_tsupport _ h))

/-- Integer transitions.
Add the rounding errors on the active triple intersections. -/
theorem Weights.transition (h : F.Accurate d) (hi : x ∈ F.U i) (hj : x ∈ F.U j) :
    w.adjusted d j x - w.adjusted d i x = ↑(round (d * F.jump i j x)) := by
  have he : ∑ k, w.fn k x * remainder d (F.jump i k x) =
      remainder d (F.jump i j x) + ∑ k, w.fn k x * remainder d (F.jump j k x) := by
    have ha : ∑ k, w.fn k x * remainder d (F.jump i j x) = remainder d (F.jump i j x) := by
      rw [← Finset.sum_mul,w.one,one_mul]
    rw [← ha,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x ∈ F.U k
    · rw [← h.add hi hj hk,mul_add]
    simp [w.inactive hk]
  rw [Weights.adjusted,Weights.adjusted,he,remainder,jump]
  ring

/-- Local expression.
Keep the active errors fixed in a neighborhood of the point. -/
theorem Weights.local_formula (d : ℝ) (hi : x ∈ F.U i) :
    w.adjusted d i =ᶠ[𝓝 x] fun y =>
      d * (F.box i).clock y + ∑ k, w.fn k y * remainder d (F.jump i k x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ k, w.fn k y * remainder d (F.jump i k y) =
      w.fn k y * remainder d (F.jump i k x) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : x ∈ F.U k
    · filter_upwards [(F.box i).clock_difference (F.box k) (F.source hi)
        (F.source hk)] with y hy
      rw [jump,jump,hy]
    have hx : x ∈ (tsupport (w.fn k))ᶜ := fun hx => hk (w.support _ hx)
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (w.fn k) from hy)]
  filter_upwards [h] with y hy
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => hy k)

/-- Differentiability of the corrected clock.
Use the local expression with constant errors. -/
theorem Weights.adjusted_smooth (d : ℝ) (hi : x ∈ F.U i) :
    ContMDiffAt I₃ I₁ 1 (w.adjusted d i) x := by
  have hc : ContMDiff I₃ I₁ 1 (fun y => ∑ k, w.fn k y * remainder d (F.jump i k x)) :=
    contMDiff_finsetSum fun k _ => (w.smooth k).mul contMDiff_const
  have hd : ContMDiffAt I₃ I₁ 1 (fun y => d * (F.box i).clock y) x :=
    contMDiffAt_const.mul (clock_smooth hi)
  exact (hd.add (hc x)).congr_of_eventuallyEq (w.local_formula d hi)

end
end Flows.Anosov.Flow.Plante.ClockAtlas
