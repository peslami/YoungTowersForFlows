module

public import Flows.Framework.Profiles.OutputVariation

/-! # Regularity after a future-dependent height shift -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

open Past Tower
open scoped ENNReal
noncomputable section
open Function
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Height derivative and future variation.
A common coefficient controls the derivative norm and the
Hölder seminorm of the height functions in the future coordinate. -/
def EntryRegular (v : X → ℝ → ℝ) (γ K : ℝ) : Prop :=
  (∀ x, Differentiable ℝ (v x)) ∧
  (∀ x, HeightBound (deriv (v x)) K) ∧
  ∀ x z, HeightBound (fun s => v x s - v z s) (K * dist x z ^ γ)

/-- Derivative at the shifted origin.
The shift is constant on each height line. -/
theorem stable_output_gradient (T : YoungStructure ψ X Y ι) (u : Profile X Y)
    (Q : ℝ) (j : ℕ) (x : X) (hu : HeightBound (u.value x) K) :
    Differentiable ℝ ((T.atStable (u.output Q j)).value x) ∧
    HeightBound (deriv ((T.atStable (u.output Q j)).value x)) (4/dyadicWidth Q j*K) := by
  let v := T.B.shift x u.past
  have he : (T.atStable (u.output Q j)).value x =
      fun s => heightOutput Q j (u.value x) (s+v) := by
    funext s
    simp only [atStable,Profile.output_eq,Profile.output_past,v]
  rw [he]
  constructor
  · intro s
    exact ((height_output_diff (u.height_integrable x) Q j _).hasDerivAt.comp_add_const s v).differentiableAt
  apply (height_output_gradient hu (u.slice x) (u.height_integrable x) Q j).translated (a := -v)
  exact Eventually.of_forall fun s => by rw [deriv_comp_add_const,sub_neg_eq_add]

/-- Separating the two changes.
First change the future while keeping the shift fixed. Then
translate the second profile to its own stable origin. -/
theorem stable_output_variation (T : YoungStructure ψ X Y ι) (u : Profile X Y)
    (Q : ℝ) (j : ℕ) (x z : X) (hu : HeightBound (u.value z) K)
    (hd : HeightBound (fun s => u.value x s - u.value z s) L) :
    HeightBound (fun s => (T.atStable (u.output Q j)).value x s -
      (T.atStable (u.output Q j)).value z s)
      (2*(2*L + |T.B.shift x u.past - T.B.shift z u.past| * (4/dyadicWidth Q j*K))) := by
  let a := T.B.shift x u.past
  let b := T.B.shift z u.past
  let w := u.output Q j
  have hh : HeightBound (fun s => w.value x (s+a) - w.value z (s+a)) (2*L) :=
    (output_future u hd Q j).translated (a := -a) (Eventually.of_forall fun s => by rw [sub_neg_eq_add])
  have hm (p : X) (v : ℝ) : Measurable (fun s => w.value p (s+v)) :=
    (w.slice p).comp (measurable_id.add measurable_const)
  have h := hh.add_bound (output_translation u hu Q j a b)
    ((hm x a).sub (hm z a)) ((hm z a).sub (hm z b)) le_rfl
  simp only [w,sub_add_sub_cancel] at h
  simp only [atStable,Profile.output_past]
  exact h

/-- Scale bound on one stable output.
The future diameter is at most one. Thus the shift estimate
also holds with the smaller amplitude exponent. -/
theorem stable_output_regular (T : YoungStructure ψ X Y ι) (hpos : 0 < γ) (hγ : γ ≤ T.ζ)
    (hk : 0 < K) (hu : ∀ x, HeightBound (u.value x) K)
    (hd : ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K*dist x z ^ γ))
    (hq : 0 ≤ Q) (j : ℕ) :
    EntryRegular (T.atStable (u.output Q j)).value γ ((4+8*T.C)*K/dyadicWidth Q j) := by
  obtain ⟨hr,h₁,h₂⟩ := width_bounds hq j
  have hc := T.constant
  refine ⟨fun x => (T.stable_output_gradient u Q j x (hu x)).1,fun x =>
    (T.stable_output_gradient u Q j x (hu x)).2.mono ?_,fun x z =>
      (T.stable_output_variation u Q j x z (hu z) (hd x z)).mono ?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  have he := (T.regular x z u.past).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z) hγ
      (fun _ hz => by linarith))
    (by linarith : 0 ≤ T.C))
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4/dyadicWidth Q j*K)))
    (by norm_num : (0:ℝ) ≤ 2))
  have hh := mul_le_of_le_one_right (show 0 ≤ dist x z ^ γ by positivity) (h₁.trans h₂)
  field_simp
  linarith

end
end Flows.Framework.YoungStructure
