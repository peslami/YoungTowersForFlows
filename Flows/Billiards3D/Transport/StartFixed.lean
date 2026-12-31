import Flows.Billiards3D.Transport.StartFTC

/-! # The endpoint identity with a signed clock correction -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}



/-- Exchange the clock integral and the tilt integral. -/
theorem tilt_swap {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 1 ×ˢ univ))
    (hk : Continuous κ) (hc : HasCompactSupport κ) :
    (∫ s, κ s * ∫ l in Icc (0:ℝ) 1, f l s) =
      ∫ l in Icc (0:ℝ) 1, ∫ s, κ s * f l s := by
  let v := fun l s => κ s * f l s
  have hi : Integrable (Function.uncurry v)
      ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    have ht : ContinuousOn (Function.uncurry v) (Icc (0:ℝ) 1 ×ˢ univ) :=
      (hk.comp continuous_snd).continuousOn.mul hf
    have h := (ht.mono (Set.prod_mono_right (subset_univ (tsupport κ)))).integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod hc)
    have he : (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (tsupport κ)) =
        ((volume.restrict (Icc (0:ℝ) 1)).prod volume).restrict (univ ×ˢ tsupport κ) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [IntegrableOn,← Measure.prod_restrict,he,← IntegrableOn] at h
    rw [← integrable_indicator_iff (MeasurableSet.univ.prod (isClosed_tsupport κ).measurableSet)] at h
    convert h using 1
    funext x
    by_cases hx : x.2 ∈ tsupport κ
    · exact (indicator_of_mem (show x ∈ univ ×ˢ tsupport κ from ⟨mem_univ _,hx⟩) _).symm
    rw [indicator_of_notMem (show x ∉ univ ×ˢ tsupport κ from fun h => hx h.2)]
    simp [Function.uncurry,v,image_eq_zero_of_notMem_tsupport hx]
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap hi).symm

/-- For Lemma 22.9. The endpoint difference at each fixed foot.
The second term uses the signed derivative of the clock kernel. -/
theorem start_fixed (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hh : ContDiff ℝ 1 H)
    (hk : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    (∫ s, κ s * (H (start F τ g z a u 1 s)-H (start F τ g z a u 0 s))) =
      ∫ l in Icc (0:ℝ) 1,
        (∫ s, κ s * angularTest H (start F τ g z a u l s) (vertical F g a l u)) +
        (∫ s, (-⟪a,u-z⟫ * deriv κ s) * H (start F τ g z a u l s)) := by
  simp_rw [← tilt_difference hg ha hh]
  rw [tilt_swap (tilt_cont hg ha hh) hk.continuous hc]
  exact integral_congr_ae (ae_of_all _ fun _ => fixed_tilt hh hk hc)

end Flows.Billiards3D.Front.Rotation
