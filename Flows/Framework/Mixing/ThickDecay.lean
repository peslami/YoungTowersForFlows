module

public import Flows.Framework.Mixing.WindowAverage

/-! # Decay for thickened unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
namespace Thickening
variable {ξ γ N : ℝ} {k : ℝ → ℝ} {F : X → ℝ}

/-- Decay for a height kernel. The observation
of the product profile is the integral of the averaged test
against the prescribed future density. -/
theorem Kernel.decay (h : Kernel k δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (hp : PlaqueRate T μ ξ 2 P d) (hx : 0 < ξ) (hx' : ξ ≤ 1) (hγ : ξ ≤ γ)
    (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N)
    (hu : ∀ x z, |F x - F z| ≤ N * dist x z ^ γ)
    (hg : FlowTest ψ L g) (ht : 0 ≤ t) :
    |(∫ x, F x * average ψ k g t (T.u (x,y)) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤ P * (N*K) * L * Real.exp (-d*t) := by
  have he := hp _ _ (h.regular hs hk y hm hn hf T.future.2.2.2 hx hx' hγ hu) L g hg t ht
  rw [h.profile_mass] at he
  simpa only [Profile.observe,profile,mul_assoc,integral_const_mul,average] using he

/-- Decay on the original plaque at a chosen
scale. The averaging error and the plaque error are estimated
separately. -/
theorem at_scale (hd : 0 < δ) (hs : δ ≤ 1)
    (hp : PlaqueRate T μ ξ 2 P d) (hP : 0 < P)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (hγ : ξ ≤ γ)
    (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N)
    (hu : ∀ x z, |F x - F z| ≤ N * dist x z ^ γ)
    (hg : FlowTest ψ L g) (ht : 0 ≤ t) :
    |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤
      N * (L*δ) + P * (N*δ⁻¹) * L * Real.exp (-d*t) := by
  let _ := T.phase_borel
  have h := interval_kernel hd hs hx hx'
  have ho : Measurable fun x => T.u (x,y) :=
    T.unstable_origin.comp (measurable_id.prodMk measurable_const)
  refine (abs_sub_le _ _ _).trans (add_le_add (h.weighted hg T.mass hm hf ho t)
    ((h.decay hs (by positivity) hp hx (by linarith) hγ y hm hn hf hu hg ht).trans ?_))
  have hL := hg.constant
  have he : δ ^ (-(1/2:ℝ)-ξ) ≤ δ⁻¹ := by
    simpa only [Real.rpow_neg hd.le,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hs (show (-1:ℝ) ≤ -(1/2:ℝ)-ξ by linarith)
  gcongr

end Thickening
end Flows.Framework
