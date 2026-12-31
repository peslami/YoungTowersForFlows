import Flows.Billiards3D.Transport.EndLocalAngular
import Flows.Billiards3D.Rotation.RotationOrbitInitialIdentity

/-! # Initial angular density and support of the transported vectors -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
variable {D : Disk} {ψ : E2 → ℝ} {κ : ℝ → ℝ} {L C : ℝ} {H : J → ℝ}

/-- Nonzero vectors have a retained history. -/
theorem retained_vector (hm : tsupport D.m ⊆ ball D.z D.δ) (k : ℕ) (p : Label)
    (hv : D.v k p ≠ 0) :
    ∀ i < k, χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ i p ≠ 0 := by
  obtain ⟨u,t⟩ := p
  unfold v at hv
  split at hv
  case isFalse => exact absurd rfl hv
  case isTrue ht =>
    have hw : D.weight k (u,t) ≠ 0 := fun h => hv (by rw [h,zero_smul])
    have hu := hm (subset_closure (show u ∈ Function.support D.m from
      right_ne_zero_of_mul (left_ne_zero_of_mul hw)))
    intro i hi
    rw [χ,Function.comp_apply,point_eq hu (Ioo_subset_Icc_self ht)]
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul
      (show D.δ^2 * D.m u * ∏ j ∈ Finset.range k, D.cut j (u,t) ≠ 0 from hw)))
      i (Finset.mem_range.mpr hi)

/-- For Lemma 22.9. Initial identity with vanishing endpoint vectors. -/
theorem first_identity (h : Kernels D.z D.δ D.e C D.m ψ κ) (hd : 0 < D.δ)
    (hc : 0 ≤ C) (he : D.e ≤ 1) (ha : ‖D.a‖ ≤ D.e) (hb : ‖D.a‖ ≤ 1/4)
    (hr : Regular (ball D.z D.δ) D.τ D.g L) (hk : ContDiff ℝ 1 κ)
    (hm : ContDiff ℝ 1 D.m) (hs : tsupport D.m ⊆ ball D.z D.δ)
    (hh : ContDiff ℝ 1 H) (hH : HasCompactSupport H) :
    Identity D.z D.δ κ (Function.uncurry (D.label 0))
      (Function.uncurry (seed D.δ D.z D.a D.m κ)) (D.v 0) H := by
  have h₀ := seed_identity (T := D.T) (P := D.P) (F := D.F)
    h hd hc he ha hb le_rfl hr hk hm hs hh hH
  refine ⟨h₀.1,h₀.2.trans (integral_congr_ae ?_)⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (interior_mass D.z hd).2] with x hx
  have heq : D.v 0 x.1 = (D.δ^2*D.m x.1.1) • vertical D.F D.g D.a x.1.2 x.1.1 := by
    simp [v,hx.2,weight,angle]
  simp only [heq,label]

end Flows.Billiards3D.Front.Rotation.Transport.Disk
