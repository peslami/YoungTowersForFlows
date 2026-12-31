module

public import Flows.Framework.Replacement.ReplacementMass

/-! # Comparing the two replacement scales -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}

/-- Decreasing a height weight.
A smaller exponent decreases the weighted square pointwise. -/
theorem WeightedHeight.relax (hm : Measurable f) (h : WeightedHeight f a d K)
    (he : b ≤ a) (hk : K ≤ L) : WeightedHeight f b d L := by
  have hw : Measurable (fun s : ℝ => Real.exp (b*|s+d|)) := by fun_prop
  apply HeightBound.mono _ hk
  refine HeightBound.majorize (hw.mul hm) h.2.1 (fun s => ?_) h.1 h.2.2
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (abs_nonneg _))) _) (sq_nonneg _)

end
end Flows.Framework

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

variable {A B b r : ℝ}

/-- Stable profile estimates.
Keep the weighted value, derivative and future regularity together.
The integrated smallness estimate is supplied separately. -/
def StableBounds (a C γ q : ℝ) (v : X → ℝ → ℝ) : Prop :=
  Measurable (uncurry v) ∧
  (∀ x y, WeightedHeight (V.atUnstable v (x,y)) a 0 (C*Real.exp (C*q))) ∧
  (∀ x y, ∃ h : SobolevLine (V.atUnstable v (x,y)),
    WeightedHeight (deriv h.value) a 0 (C*Real.exp (C*q))) ∧
  (∀ x z y, WeightedHeight (fun s => V.atUnstable v (x,y) s - V.atUnstable v (z,y) s)
    a 0 (C*Real.exp (C*q)*dist x z ^ γ))

/-- Comparison after a delay.
The error uses the elapsed time after the delay, which is zero
for every positive index. -/
def Compares (u w : Profile X Y) (Q : ℝ) (j : ℕ) (D C c q : ℝ) (v : X → ℝ → ℝ) : Prop :=
  ∀ g, UnitLip g → ∀ t : ℝ, D ≤ t →
    |u.centered w ψ T.u T.ν Q j t g - V.stableObservation v (t-D) g| ≤
      C*Real.exp (C*q-c*(t-D))

/-- Comparison of constants.
The two indices may use different growth and decay rates. -/
theorem replacement_le (hC : 0 ≤ C) (hA : C ≤ A) (hq : 0 ≤ q) (hr : q ≤ r)
    (hb : b ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    C*Real.exp (C*q-c*t) ≤ A*Real.exp (A*r-b*t) := by
  exact mul_le_mul hA (Real.exp_le_exp.mpr (sub_le_sub
    (mul_le_mul hA hr hq (hC.trans hA)) (mul_le_mul_of_nonneg_right hb ht)))
    (Real.exp_pos _).le (hC.trans hA)

/-- Uniform bounds on the larger scale.
The height displacement is the same on both sides. -/
theorem StableBounds.enlarge {V : T.Realization} (h : V.StableBounds a C γ q v)
    (hC : 0 ≤ C) (hA : C ≤ A) (hq : 0 ≤ q) (hr : q ≤ r) (hB : B ≤ a) :
    V.StableBounds B A γ r v := by
  obtain ⟨hm,hf,hg,hd⟩ := h
  have he : C*Real.exp (C*q) ≤ A*Real.exp (A*r) := by
    simpa using replacement_le hC hA hq hr (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have hv (x y) : Measurable (V.atUnstable v (x,y)) :=
    Measurable.of_uncurry_left (V.measurable_atUnstable hm)
  refine ⟨hm,fun x y => (hf x y).relax (hv x y) hB he,?_,fun x z y =>
    (hd x z y).relax ((hv x y).sub (hv z y)) hB
      (mul_le_mul_of_nonneg_right he (by positivity))⟩
  intro x y
  obtain ⟨k,hk⟩ := hg x y
  exact ⟨k,hk.relax (measurable_deriv _) hB he⟩

end
end Flows.Framework.YoungStructure.Realization
