module

public import Flows.Framework.ReturnMaps.PlaqueCocycle

/-! # Distortion of the inverse quotient Jacobian -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X}
namespace PlaqueJacobian
variable {e : ι → Y → Y} {J : ι → X → Y → ℝ} {H : Y → Y → X → ℝ} {K β : ℝ}
variable {μ : Measure X} {ν : ι → Measure X} {y : Y}

/-- Weight on a fixed reference plaque.
Compare the arrival plaque with the reference plaque at the
arrival future. The return Jacobian uses the reference plaque
at departure. -/
noncomputable def quotient (B : BranchData X Y ι) (J : ι → X → Y → ℝ)
    (H : Y → Y → X → ℝ) (y : Y) :=
  weight B (fun i x => J i x y) (fun i => H (B.stable i y) y)

variable (g : PlaqueJacobian B F A μ ν (fun i x => J i x y) (fun i => H (B.stable i y) y))
    (d : Cocycle F A B.stable J H K β)
include g d

/-- Logarithmic distortion on arrival cylinders.
Taking the common inverse branch provides one extra departure.
The stable holonomy term determines the slower rate. -/
theorem distortion (hu : futures.UniqueStrip F A) (i : ι) (x z : futures F A) (n : ℕ)
    (h : ∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) :
    |Real.log (quotient B J H y i x.val) - Real.log (quotient B J H y i z.val)| ≤
      (2 * (4*K) * (1-β)⁻¹ + K) * Real.sqrt β ^ n := by
  let p := g.reference.preFuture i
  have lab (a : futures F A) : futures.label (p a) = i :=
    hu _ (p a).property _ i (futures.inside _) (g.inside i a)
  have ret (a : futures F A) : futures.shift (p a) = a := Subtype.ext (g.right i a)
  have hc : ∀ j < n+1, futures.label (futures.shift^[j] (p x)) =
      futures.label (futures.shift^[j] (p z)) := by
    rintro (_ | j) hj
    · exact (lab x).trans (lab z).symm
    · rw [iterate_succ_apply,iterate_succ_apply,ret,ret]
      exact h j (by omega)
  have hj := d.unstable (p x) (p z) (n+1) (Nat.succ_pos _) hc y
  rw [lab,lab] at hj
  have hb : β ^ (n+1) ≤ Real.sqrt β ^ n :=
    (pow_le_pow_of_le_one d.positive.le d.strict.le (Nat.le_succ n)).trans
      (pow_le_pow_left₀ d.positive.le
        (Real.le_sqrt_of_sq_le (by nlinarith [d.positive,d.strict])) n)
  have hw : |J i (B.inverse i x) y - J i (B.inverse i z) y| ≤ K * Real.sqrt β ^ n :=
    hj.trans (mul_le_mul_of_nonneg_left hb d.constant)
  simp only [quotient,weight,Real.log_exp]
  rw [add_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (d.variation h (B.stable i y) y) hw)

end PlaqueJacobian
end Flows.Framework
