import Flows.Billiards3D.Transport.PartsImpact

/-! # The correction density relative to transported plane area -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Chart

variable {ρ j p c η : E2 → ℝ} {Y : Fin 2 → E2 → ℝ} {v : Fin 2 → E2}
  {x : E2} {C J E R : ℝ}

/-- The chart multiplier before the current cutoff.
The factor ρ is the density of the transported plane volume,
j is the initial smooth density and p is the product of earlier cutoffs. -/
def multiplier (ρ j p : E2 → ℝ) := ρ * (j * p)

/-- One component of the divergence relative to ρ. -/
def component (ρ j p c : E2 → ℝ) (Y : Fin 2 → E2 → ℝ)
    (v : Fin 2 → E2) (x : E2) (i : Fin 2) :=
  (fderiv ℝ ρ x (v i) / ρ x * (j x * (p x * c x)) +
    fderiv ℝ j x (v i) * (p x * c x) + j x * fderiv ℝ (p*c) x (v i)) * Y i x +
      j x * (p x * c x) * fderiv ℝ (Y i) x (v i)

/-- Signed density in the original area coordinates. -/
def coefficient (ρ j p c η : E2 → ℝ) (Y : Fin 2 → E2 → ℝ)
    (v : Fin 2 → E2) (x : E2) :=
  j x * (p x * η x) - ∑ i, component ρ j p c Y v x i

/-- The chart density cancels in the signed correction. -/
theorem correction_eq (hρ : DifferentiableAt ℝ ρ x) (hn : ρ x ≠ 0)
    (hj : DifferentiableAt ℝ j x) (hc : DifferentiableAt ℝ (p*c) x)
    (hY : ∀ i, DifferentiableAt ℝ (Y i) x) (v : Fin 2 → E2) (η : E2 → ℝ) :
    correction (multiplier ρ j p) c η Y v x = ρ x * coefficient ρ j p c η Y v x := by
  rw [correction,coefficient,mul_sub,Finset.mul_sum]
  congr 1
  · simp only [multiplier,Pi.mul_apply]; ring
  apply Finset.sum_congr rfl
  intro i _
  have he : flux (multiplier ρ j p) c Y i = ρ * (j * (p*c)) * Y i := by
    ext u
    simp only [flux,multiplier,Pi.mul_apply]
    ring
  rw [he,((hρ.hasFDerivAt.mul (hj.hasFDerivAt.mul hc.hasFDerivAt)).mul
    (hY i).hasFDerivAt).fderiv]
  simp only [component,add_apply,smul_apply,Pi.mul_apply,smul_eq_mul]
  field_simp
  ring

/-- Bounds for a correction at one regular point.
The scales J, E and R measure the initial density, angular
amplitude and inverse grazing width, respectively. -/
structure Bounds (ρ j p c : E2 → ℝ) (Y : Fin 2 → E2 → ℝ)
    (v : Fin 2 → E2) (x : E2) (C J E R : ℝ) : Prop where
  product : |p x * c x| ≤ 1
  size : |j x| ≤ J
  density : ∀ i, |fderiv ℝ ρ x (v i) / ρ x| ≤ C*R
  initial : ∀ i, |fderiv ℝ j x (v i)| ≤ J*R
  cuts : ∀ i, |fderiv ℝ (p*c) x (v i)| ≤ C*R
  tangent : ∀ i, |Y i x| ≤ E
  divergence : ∀ i, |fderiv ℝ (Y i) x (v i)| ≤ C*E*R

/-- One divergence term. -/
theorem component_bound (h : Bounds ρ j p c Y v x C J E R) (i : Fin 2) :
    |component ρ j p c Y v x i| ≤ (3*C+1)*J*E*R := by
  have a := (abs_nonneg _).trans h.size
  have b := (abs_nonneg _).trans (h.density i)
  have h₁ : |j x*(p x*c x)| ≤ J := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h.product).trans h.size
  unfold component
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (j x*(p x*c x))]
  refine le_trans ?_ (le_of_eq (show (C*R*J + J*R + J*(C*R))*E + J*(C*E*R) = _ by ring))
  refine add_le_add (mul_le_mul ?_ (h.tangent i) (abs_nonneg _) ?_)
    (mul_le_mul h₁ (h.divergence i) (abs_nonneg _) a)
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul (h.density i) h₁ (abs_nonneg _) b
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h.product).trans (h.initial i)
    · rw [abs_mul]; exact mul_le_mul h.size (h.cuts i) (abs_nonneg _) a
  · exact add_nonneg (add_nonneg (mul_nonneg b a) ((abs_nonneg _).trans (h.initial i))) (mul_nonneg a b)

/-- The uniform bound on the signed density. -/
theorem coefficient_bound (h : Bounds ρ j p c Y v x C J E R)
    (hη : |p x*η x| ≤ C*E*R) :
    |coefficient ρ j p c η Y v x| ≤ (7*C+2)*J*E*R := by
  unfold coefficient
  rw [Fin.sum_univ_two]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul h.size hη (abs_nonneg _) ((abs_nonneg _).trans h.size))
    ((abs_add_le _ _).trans (add_le_add (component_bound h 0) (component_bound h 1)))).trans
    (le_of_eq (by ring))

end Chart
end Flows.Billiards3D.Front.Rotation
