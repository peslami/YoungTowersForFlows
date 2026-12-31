module

public import Flows.Framework.Profiles.TentContraction
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Continuity of height translations in the square integral norm -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
open scoped Topology RealInnerProductSpace
local notation "H" => Lp ℝ 2 (volume : Measure ℝ)

/-- Squared norm of a representative.
Compute the real inner product of the function with itself. -/
theorem height_norm_sq (u : H) :
    (∫ s, u s ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

/-- Small translations.
Apply continuity of composition in L² to the family of translations. -/
theorem small_translations (u : H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:ℝ), HeightBound (fun s => u (s-v) - u s) ε := by
  let g : C(ℝ, C(ℝ, ℝ)) :=
    (⟨fun p : ℝ × ℝ => p.2-p.1,continuous_snd.sub continuous_fst⟩ : C(ℝ × ℝ, ℝ)).curry
  have hp (v : ℝ) : MeasurePreserving (g v) volume volume :=
    measurePreserving_sub_right volume v
  let w (v : ℝ) : H := Lp.compMeasurePreserving (g v) (hp v) u
  have hw : Continuous w :=
    continuous_const.compMeasurePreservingLp g.continuous hp (by norm_num)
  have hz : w 0 = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u (hp 0)] with s hs
    exact hs.trans (by change u (s-0) = u s; rw [sub_zero])
  have ht : Tendsto (fun v => ‖w v - u‖) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.sub_apply,hz,sub_self,norm_zero] using ((hw.sub continuous_const).norm.tendsto 0 :
      Tendsto (fun v => ‖w v - u‖) (𝓝 0) (𝓝 ‖w 0 - u‖))
  filter_upwards [ht.eventually (gt_mem_nhds he)] with v hv
  have ha : (fun s => (w v - u : H) s ^ 2) =ᵐ[volume] fun s => (u (s-v) - u s)^2 := by
    filter_upwards [Lp.coeFn_sub (w v) u,Lp.coeFn_compMeasurePreserving u (hp v)] with s hs h
    exact congrArg (· ^ 2) (hs.trans (congrArg (· - u s) h))
  refine ⟨he.le,(Lp.memLp (w v - u)).integrable_sq.congr ha,?_⟩
  rw [← integral_congr_ae ha,height_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hv) _

end
end Flows.Framework
