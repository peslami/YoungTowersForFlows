import Flows.Billiards3D.Transport.PartsLipschitz

/-! # The chart correction for a compact Lipschitz flux -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {m χ η φ ψ : E2 → ℝ} {Y : Fin 2 → E2 → ℝ} {v : Fin 2 → E2}

/-- The flux in a chart at fixed tilt and time.
The multiplier includes the density and all previous cutoffs. -/
def flux (m χ : E2 → ℝ) (Y : Fin 2 → E2 → ℝ) (i : Fin 2) (u : E2) :=
  m u * χ u * Y i u

/-- The signed correction. -/
def correction (m χ η : E2 → ℝ) (Y : Fin 2 → E2 → ℝ) (v : Fin 2 → E2) (u : E2) :=
  m u * η u - ∑ i, fderiv ℝ (flux m χ Y i) u (v i)


/-- Integration by parts before subdivision. -/
theorem parts (hp : ∀ i, ∀ x ∈ tsupport (flux m χ Y i), ContDiffAt ℝ 1 φ x)
    (hf : ∀ i, LocallyLipschitz (flux m χ Y i)) (hc : ∀ i, HasCompactSupport (flux m χ Y i))
    (hη : Integrable (fun u => m u * η u * φ u))
    (hψ : Integrable (fun u => m u * χ u * ψ u)) (v : Fin 2 → E2) :
    (∫ u, m u * (η u * φ u + χ u *
      (fderiv ℝ φ u (∑ i, Y i u • v i) + ψ u))) =
      (∫ u, m u * χ u * ψ u) + ∫ u, correction m χ η Y v u * φ u := by
  have hi (i) := compact_parts (hf i) (hc i) (hp i) (v i)
  have he (u : E2) : m u * (η u * φ u + χ u *
      (fderiv ℝ φ u (∑ i, Y i u • v i) + ψ u)) =
      m u * χ u * ψ u + (m u * η u * φ u +
        ∑ i, flux m χ Y i u * fderiv ℝ φ u (v i)) := by
    simp [Fin.sum_univ_two,flux]
    ring
  simp_rw [he,correction,sub_mul,Finset.sum_mul]
  have h₁ (i) (_ : i ∈ Finset.univ) := (hi i).1
  have h₂ (i) (_ : i ∈ Finset.univ) := (hi i).2.1
  have hh : Integrable (fun u => m u * η u * φ u +
      ∑ i, flux m χ Y i u * fderiv ℝ φ u (v i)) := hη.add (integrable_finsetSum _ h₁)
  rw [integral_add hψ hh,integral_add hη
    (integrable_finsetSum _ h₁),integral_sub hη (integrable_finsetSum _ h₂),
    integral_finsetSum _ h₁,integral_finsetSum _ h₂,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp_rw [fun i => (hi i).2.2]

end Flows.Billiards3D.Front.Rotation
