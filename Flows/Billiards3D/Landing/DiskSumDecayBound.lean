import Flows.Billiards3D.Landing.DiskSumPlane
import Flows.Billiards3D.Fronts.FrontHolderWeight
import Flows.Framework.Mixing.ShadowFamily

/-! # Centering with the same phase function on each heir -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ}
    {h ε A B K R M d D t δ : ℝ}

/-- Approximation by disk sums up to a fixed scale.
Use the same function for the original observation and the mass comparison. -/
def DiskApprox (hT : T.FiniteHorizon) (P : Params) (ℓ : StdPair) (f : E3 × E3 → ℝ)
    (h ε A B K : ℝ) :=
  ∀ η : ℝ, 0 < η → η ≤ ε →
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 (K/η^26) ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
      |(∫ x, f x * G ((flow hT).act (t+h) (Motion.project hT x)) ∂ℓ.meas) -
        ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ B*L*(1+ℓ.bdry)*η^P.γ

/-- Extension to all scales up to one.
Keep the upper cutoff for large scales and enlarge the norm constant. -/
theorem DiskApprox.extend (ha : DiskApprox hT P ℓ f h ε A B K)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ ℓ.bdry)
    (hd : 0 < δ) (hs : δ ≤ 1) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 (K/ε^26 * δ^(-(26:ℝ))) ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
      |(∫ x, f x * G ((flow hT).act (t+h) (Motion.project hT x)) ∂ℓ.meas) -
        ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ B*L*(1+ℓ.bdry)*δ^P.γ := by
  obtain ⟨ρ,hr,he⟩ := ha (min δ ε) (lt_min hd hε) (min_le_right _ _)
  have hu : ε*δ ≤ min δ ε := le_min (mul_le_of_le_one_left hd.le hε')
    (mul_le_of_le_one_right hε.le hs)
  have hk : K/(min δ ε)^26 ≤ K/ε^26 * δ^(-(26:ℝ)) := by
    rw [rpow_neg hd.le,← div_eq_mul_inv,div_div]
    norm_num
    rw [← mul_pow]
    exact div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ (by positivity) hu 26)
  refine ⟨ρ,⟨hr.nonneg.trans hk,fun p => (hr.bound p).trans hk,
    fun p q => (hr.variation p q).trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩,?_⟩
  intro G L hg t ht
  have hl := zero_le_one.trans hg.constant
  exact (he G L hg t ht).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (min_le_left _ _) P.γ_pos.le) (by positivity))

/-- Centered estimate at fixed time.
The unit test bounds the mass discrepancy and the phase correlation
controls the remaining centered integral. -/
theorem disk_center {ρ : Phase T → ℝ} {p q E H : ℝ}
    (hE : 0 ≤ E)
    (ha : ∀ G L, FlowTest (flow hT) L G →
      |(∫ x, f x * G (observeAt hT p x) ∂ℓ.meas) -
        ∫ y, ρ y * G ((flow hT).act q y) ∂vol hT| ≤ E*L)
    (hc : ∀ G L, FlowTest (flow hT) L G →
      ‖correlation (flow hT) (vol hT) ρ G q‖ ≤ H*L) :
    TestBound hT ℓ.meas (observeAt hT p) f (2*E+H) := by
  intro L G hg
  have hm := ha _ _ (FlowTest.one (flow hT))
  simp only [mul_one] at hm
  have hb : |∫ y, G y ∂vol hT| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact mean_bound (vol_unit hT) (fun x => by rw [Real.norm_eq_abs]; exact hg.bound x)
  have hj := hc G L hg
  rw [Real.norm_eq_abs,correlation] at hj
  refine (abs_sub_le _ _ _).trans ((add_le_add (ha G L hg) ?_).trans
    (show E*L + (H*L+E*L) ≤ (2*E+H)*L by ring_nf; exact le_rfl))
  refine (abs_sub_le _ _ _).trans (add_le_add hj ?_)
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans
    (hm.trans (le_mul_of_one_le_right hE hg.constant))

end Flows.Billiards3D.Front.Rotation
