module

public import Flows.Anosov.Plante.PlanteClocks

/-! # An atlas with integer transitions and positive speed -/

@[expose] public section
open Set Filter Metric Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {d : ℝ} {i j k : ι} {x : M}

section
variable [Fintype ι] (w : F.Weights)

/-- Uniform derivative estimate.
Bound the change in speed by the sum of the absolute weight derivatives. -/
theorem Weights.adjusted_derivative (d : ℝ) (hi : x ∈ F.U i) :
    ∃ v, HasDerivAt (fun t => w.adjusted d i (A.act t x)) v 0 ∧ |v-d| ≤ w.bound := by
  let a := fun k => remainder d (F.jump i k x)
  let u := ∑ k, rate A (w.fn k) x * a k
  refine ⟨d+u,?_,?_⟩
  · have h₁ : HasDerivAt (fun t => d * ((F.box i).clock x + t)) d 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).const_add ((F.box i).clock x)).const_mul d
    have h₂ : HasDerivAt (fun t => ∑ k, w.fn k (A.act t x) * a k) u 0 :=
      HasDerivAt.fun_sum fun k _ => (rate_deriv A (w.smooth k) x).mul_const _
    have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have hg : Tendsto (fun t => A.act t x) (𝓝 0) (𝓝 x) := by
      simpa only [A.zero] using (A.trajectories x 0).continuousAt.tendsto
    refine (h₁.add h₂).congr_of_eventuallyEq ?_
    filter_upwards [hg.eventually (w.local_formula d hi),
      ht.eventually ((F.box i).clock_shift (F.source hi))] with t ht he
    change (F.box i).clock (A.act t x) = (F.box i).clock x + t at he
    rw [ht,he]
    rfl
  rw [add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (w.rates x))
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))

end

/-- Integral atlas.
Require positive rates bounded above and below and locally constant integer transitions. -/
structure Integral (F : ClockAtlas A ι) where
  f : ι → M → ℝ
  D : ℝ
  lower : 1 ≤ D
  smooth : ∀ i, ∀ x ∈ F.U i, ContMDiffAt I₃ I₁ 1 (f i) x
  transition : ∀ i j, ∀ x ∈ F.U i, x ∈ F.U j → ∃ n : ℤ,
    ∀ᶠ y in 𝓝 x, f j y - f i y = n
  derivative : ∀ i, ∀ x ∈ F.U i, ∃ v ∈ Icc 1 D,
    HasDerivAt (fun t => f i (A.act t x)) v 0

/-- Construction of an integral atlas.
Choose a simultaneous approximation at a scale exceeding the derivative bound. -/
theorem integral [Finite ι] (F : ClockAtlas A ι) : Nonempty F.Integral := by
  let := Fintype.ofFinite ι
  obtain ⟨w⟩ := F.weights
  obtain ⟨d,hd,h⟩ := F.accurate (1+w.bound)
  refine ⟨w.adjusted d,d+w.bound,by linarith [w.nonneg],
    fun _ _ hi => w.adjusted_smooth d hi,?_,?_⟩
  · intro i j x hi hj
    refine ⟨round (d * F.jump i j x),?_⟩
    filter_upwards [(F.openU i).mem_nhds hi,(F.openU j).mem_nhds hj,
      (F.box i).clock_difference (F.box j) (F.source hi) (F.source hj)] with y hy hz he
    rw [w.transition h hy hz,jump,jump,he]
  intro i x hi
  obtain ⟨v,hv,hb⟩ := w.adjusted_derivative d hi
  exact ⟨v,⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩,hv⟩

end Flows.Anosov.Flow.Plante.ClockAtlas
