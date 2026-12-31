import Flows.Billiards3D.Transport.TransportInitial

/-! # The endpoint readings of the initial signed density -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

/-- Reading at a fixed tilt. -/
def sliceRead (m : E2 → ℝ) (κ : ℝ → ℝ) (G : E2 × ℝ → ℝ → ℝ) (l : ℝ) :=
  ∫ u, m u * ∫ s, κ s * G (u,l) s

/-- The label density cancels the plane normalization. -/
theorem plane_read (h : Kernels z δ e C m ψ κ) (hd : 0 < δ)
    (f : E2 → ℝ) : (∫ u, δ^2*m u*f u ∂planeLabels z δ) = ∫ u, m u*f u := by
  rw [planeLabels,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp_rw [mul_assoc (δ^2)]
  rw [integral_const_mul,inv_mul_cancel_left₀ (by positivity)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
    rw [show m u = 0 by by_contra h₀; exact hu (h.disk u h₀),zero_mul]

/-- Decomposition into the endpoints and the open interval. -/
theorem label_read {f : E2 × ℝ → ℝ} (hi : Integrable f (diskLabels z δ)) :
    (∫ p, f p ∂diskLabels z δ) =
    (∫ u, f (u,1) ∂planeLabels z δ) + (∫ u, f (u,0) ∂planeLabels z δ) +
    ∫ p, f p ∂interiorLabels z δ := by
  let p := fun u : E2 => (u,(1:ℝ))
  let n := fun u : E2 => (u,(0:ℝ))
  change Integrable f (((planeLabels z δ).map p + (planeLabels z δ).map n) + interiorLabels z δ) at hi
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp hi
  obtain ⟨hp,hn⟩ := integrable_add_measure.mp ha
  exact (integral_add_measure ha hb).trans (by
    rw [integral_add_measure hp hn,integral_map (by unfold p; fun_prop : Measurable p).aemeasurable
      hp.aestronglyMeasurable,integral_map (by unfold n; fun_prop : Measurable n).aemeasurable
      hn.aestronglyMeasurable])

/-- Signed endpoints with an arbitrary integrable observation. -/
theorem seed_read (h : Kernels z δ e C m ψ κ) (hd : 0 < δ)
    (hi : Integrable (fun p => ∫ s, seed δ z a m κ p s * G p s) (diskLabels z δ)) :
    read (diskLabels z δ) (seed δ z a m κ) G =
      sliceRead m κ G 1 - sliceRead m κ G 0 +
        read (interiorLabels z δ) (seed δ z a m κ) G := by
  rw [read,label_read hi]
  congr 1
  have h₁ (u) : (∫ s, seed δ z a m κ (u,1) s * G (u,1) s) =
      δ^2*m u*(∫ s, κ s * G (u,1) s) := by
    simp only [seed,ite_true,mul_assoc,integral_const_mul]
  have h₀ (u) : (∫ s, seed δ z a m κ (u,0) s * G (u,0) s) =
      -(δ^2*m u*(∫ s, κ s * G (u,0) s)) := by
    simp only [seed,zero_ne_one,ite_false,ite_true,mul_assoc,neg_mul,integral_neg,
      integral_const_mul,mul_neg]
  simp_rw [h₁,h₀,integral_neg]
  rw [plane_read h hd (fun u => ∫ s, κ s * G (u,1) s),
    plane_read h hd (fun u => ∫ s, κ s * G (u,0) s)]
  rfl

end Flows.Billiards3D.Front.Rotation.Transport
