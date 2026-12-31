import Flows.Billiards3D.Transport.StartContinuity

/-! # The initial variation and the signed clock correction -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}




local notation "I" => Icc (0:ℝ) 1
variable {D : Set E2} {R : Set ℝ} {m : E2 → ℝ} {f b : E2 → ℝ → ℝ → ℝ}


local notation "Y" => (E2 × ℝ) × ℝ


/-- Initial signed variation.
The plane measure has density m on D. The time integrals on
the right can be restricted to the closed support of the clock
kernel. The correction uses its derivative with the negative sign. -/
theorem start_disk (hg : ContinuousOn g D) (ht : ContinuousOn τ D)
    (hb : ∀ u ∈ D, ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hh : ContDiff ℝ 1 H)
    (hk : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hd : IsCompact D) (hm : Continuous m) :
    (∫ u in D, m u * ∫ s, κ s * (H (start F τ g z a u 1 s)-H (start F τ g z a u 0 s))) =
      (∫ l in I, ∫ s in tsupport κ, ∫ u in D,
        m u * (κ s * angularTest H (start F τ g z a u l s) (vertical F g a l u))) +
      (∫ l in I, ∫ s in tsupport κ, ∫ u in D,
        m u * ((-⟪a,u-z⟫ * deriv κ s) * H (start F τ g z a u l s))) := by
  obtain ⟨h₁,h₂⟩ := start_box (F := F) (z := z) (R := tsupport κ) hg ht hb ha hh hk
  rw [← OnBox.split h₁ h₂ hd hc hm]
  refine setIntegral_congr_fun hd.measurableSet fun u hu => ?_
  rw [start_fixed (hb u hu) ha hh hk hc]
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  congr 1
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    simp [image_eq_zero_of_notMem_tsupport hs]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hz := image_eq_zero_of_notMem_tsupport (show s ∉ tsupport (deriv κ) from
      fun h => hs (tsupport_deriv_subset h))
    simp [hz]

end Flows.Billiards3D.Front.Rotation
