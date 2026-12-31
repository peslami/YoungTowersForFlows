module

public import Flows.Framework.Obstructions.ObstructionContinuation
public import Flows.Framework.Obstructions.ObstructionRoof
public import Flows.Framework.Obstructions.ObstructionFrequency
public import Flows.Framework.Eigenfunctions.EigenVariation
public import Flows.Framework.Plaques.HolderEnvelope

/-! # Hölder regularity of the tests in suspension coordinates -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology NNReal
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (y₀ : Y) (b : ℝ) {χ : ℝ → ℝ}

/-- Phase at a fixed past.
The second test uses the opposite frequency. -/
def phaseTest (x : X) := Complex.exp (-(b : ℂ) * Complex.I * correction T y₀ x)

/-- Measurability of the phase. -/
theorem phaseTest_measurable : Measurable (phaseTest T y₀ b) := by
  have hm : Measurable (correction T y₀) :=
    T.shift.comp (measurable_id.prodMk measurable_const)
  unfold phaseTest
  fun_prop

/-- Unit modulus. -/
theorem phaseTest_norm (x : X) : ‖phaseTest T y₀ b x‖ = 1 :=
  phase_norm _ _

/-- Uniform phase bound. -/
theorem phaseTest_bound (x : X) : ‖phaseTest T y₀ b x‖ ≤ 1 :=
  (phaseTest_norm T y₀ b x).le

/-- Opposite phases.
At equal futures the two phases cancel. -/
theorem phaseTest_cancel (x : X) : phaseTest T y₀ b x * phaseTest T y₀ (-b) x = 1 := by
  unfold phaseTest
  rw [← Complex.exp_add,Complex.ofReal_neg]
  convert Complex.exp_zero using 2
  ring

/-- Change with the future.
The shift at the reference past has the geometric Hölder exponent. -/
theorem phaseTest_variation (x y : X) :
    ‖phaseTest T y₀ b x - phaseTest T y₀ b y‖ ≤
      (2 * |b| * T.C) * dist x y ^ T.ζ := by
  have he (x : X) : phaseTest T y₀ b x =
      Complex.exp (↑(-b * T.B.shift x y₀) * Complex.I) := by
    unfold phaseTest correction
    push_cast
    congr 1
    ring
  rw [he,he]
  refine (Realization.eigen_phase_change b _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (T.regular x y y₀) (abs_nonneg b)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Height and future variation.
The bound uses any upper bound on the two coordinate distances. -/
theorem phase_height (h : Cutoff χ T.c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x y : X) (s t D : ℝ), dist x y ≤ D → dist s t ≤ D →
      ‖phaseTest T y₀ b x * χ s - phaseTest T y₀ b y * χ t‖ ≤ K * D ^ T.ζ := by
  obtain ⟨L,hL⟩ := h.lipschitz
  have hc := T.constant
  let K : ℝ := 2 + L + 2 * |b| * T.C
  have hk : 2 ≤ K := by
    unfold K
    exact le_trans (le_add_of_nonneg_right L.coe_nonneg) (le_add_of_nonneg_right (by positivity))
  refine ⟨K,by linarith,?_⟩
  intro x y s t D hxy hst
  have hd := dist_nonneg.trans hst
  have hn (x : X) (s : ℝ) : ‖phaseTest T y₀ b x * χ s‖ ≤ 1 :=
    test_bound h (phaseTest_bound T y₀ b) (x,s)
  rcases le_total 1 D with he|he
  · refine (norm_sub_le _ _).trans ((add_le_add (hn x s) (hn y t)).trans ?_)
    exact (show (1 : ℝ)+1 ≤ K by linarith).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow he T.distortion.exponent.le))
  have hp : D ≤ D ^ T.ζ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp
      hd he T.exponent (by norm_num)
  have ht : |χ s - χ t| ≤ L * D^T.ζ := by
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hst.trans hp) L.coe_nonneg)
  have hx := (phaseTest_variation T y₀ b x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy T.distortion.exponent.le)
      (by positivity))
  rw [show phaseTest T y₀ b x * χ s - phaseTest T y₀ b y * χ t =
    phaseTest T y₀ b x * ↑(χ s - χ t) +
    (phaseTest T y₀ b x - phaseTest T y₀ b y) * χ t by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,phaseTest_norm,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h.nonneg t)]
  refine (add_le_add ht ((mul_le_of_le_one_right (norm_nonneg _) (h.le_one t)).trans hx)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)

/-- Hölder test on future and height. -/
theorem phase_holder (h : Cutoff χ T.c) :
    ∃ K : ℝ, HolderControl (test χ (phaseTest T y₀ b)) T.ζ K := by
  obtain ⟨K,hK,he⟩ := phase_height T y₀ b h
  refine ⟨K,zero_le_one.trans hK,fun w => (test_bound h (phaseTest_bound T y₀ b) w).trans hK,?_⟩
  intro w v
  exact he _ _ _ _ _ (le_max_left _ _) (le_max_right _ _)

/-- Hölder test on the suspension.
Any metric on the symbolic past gives the same estimate. -/
theorem observable_holder (h : Cutoff χ T.c) :
    ∃ K : ℝ, ∀ [MetricSpace (ℕ → ι)],
      HolderControl (observable (ι := ι) χ (phaseTest T y₀ b)) T.ζ K := by
  obtain ⟨K,hK,he⟩ := phase_height T y₀ b h
  refine ⟨K,fun [_] => ⟨zero_le_one.trans hK,fun w =>
    (test_bound h (phaseTest_bound T y₀ b) (w.1.1,w.2)).trans hK,?_⟩⟩
  intro w v
  exact he _ _ _ _ _ ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

end
end Flows.Framework.YoungStructure.Obstruction
