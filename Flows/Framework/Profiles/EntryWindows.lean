module

public import Flows.Framework.Profiles.JointContraction
public import Flows.Framework.Plaques.OrbitWindow

/-! # Stable observation errors on finite height intervals -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Difference at one height.
Keep the future and flow time fixed and change the stable coordinate. -/
def testDifference (g : M → ℝ) (y : Y) (t : ℝ) (p : X × (ℕ → ι)) (s : ℝ) :=
  g (ψ.act (t+s) (T.b (p.1,y))) - g (ψ.act (t+s) (T.b (p.1,V.π p.2)))

/-- Square integrability on bounded intervals.
Each of the two test values has absolute value at most one. -/
theorem test_square (hg : UnitLip g) (y : Y) (t : ℝ) (p : X × (ℕ → ι)) (a b : ℝ) :
    Measurable (V.testDifference g y t p) ∧
    IntegrableOn (fun s => V.testDifference g y t p s ^ 2) (Ico a b) := by
  let _ := T.phase_borel
  have hm (z : M) : Measurable (fun s => g (ψ.act (t+s) z)) :=
    (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
      ((measurable_const.add measurable_id).prodMk measurable_const))
  have he : Measurable (V.testDifference g y t p) := (hm _).sub (hm _)
  refine ⟨he,(integrableOn_const (C := (4 : ℝ)) (by simp [Real.volume_Ico])).mono'
    (he.pow_const _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)⟩
  have hb (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,testDifference]
  exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (hb _) (hb _))) 2).trans (by norm_num)

/-- Squared error over consecutive units.
The starting height a is independent of the observation time. -/
def windowError (g : M → ℝ) (y : Y) (t a : ℝ) (n : ℕ) (p : X × (ℕ → ι)) :=
  ∫ s in Ico a (a+n), V.testDifference g y t p s ^ 2

/-- Adding the last unit interval.
Its starting time is the observation time plus the starting
height and the number of preceding units. -/
theorem window_succ (hg : UnitLip g) (y : Y) (t a : ℝ) (n : ℕ) :
    V.windowError g y t a (n+1) =
      V.windowError g y t a n + V.unitError g y (t+(a+n)) := by
  funext p
  simp only [windowError,Pi.add_apply,Nat.cast_succ,← add_assoc]
  rw [← Ico_union_Ico_eq_Ico (le_add_of_nonneg_right (Nat.cast_nonneg n))
    (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)),
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (V.test_square hg y t p _ _).2 (V.test_square hg y t p _ _).2,
    setIntegral_congr_set (Ico_ae_eq_Icc (a := a+n) (b := a+n+1)),unit_window]
  simp only [unitError,orbitDifference,testDifference,sq_abs,add_assoc,add_left_comm]

/-- Integrated error on a bounded window.
Each unit contributes at most the bound for the first unit. -/
theorem window_decay (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ g, UnitLip g → ∀ y t a n,
      Integrable (V.windowError g y t a n) V.E.m ∧
      (∫ p, V.windowError g y t a n p ∂V.E.m) ≤ n*D*Real.exp (-c*(t+a)) := by
  obtain ⟨c,D,hc,hD,he⟩ := V.unit_error_decay ht
  refine ⟨c,D,hc,hD,fun g hg y t a n => ?_⟩
  induction n with
  | zero =>
    have hz : V.windowError g y t a 0 = 0 := by funext p; simp [windowError]
    simp [hz]
  | succ n ih =>
    rw [V.window_succ hg y t a n]
    have hi := (V.unit_error_bound hg y (t+(a+n))).1
    refine ⟨ih.1.add hi,?_⟩
    simp only [Pi.add_apply]
    rw [integral_add ih.1 hi,Nat.cast_succ,add_mul,one_mul,add_mul]
    refine add_le_add ih.2 ((he g hg y _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hD.le))
    exact mul_le_mul_of_nonpos_left (by simp [← add_assoc]) (neg_nonpos.mpr hc.le)

end
end Flows.Framework.YoungStructure.Realization
