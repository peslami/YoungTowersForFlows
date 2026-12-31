module

public import Flows.Framework.Obstructions.ObstructionFamily

/-! # Analytic numerator and denominator -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

variable {U : Set ℂ} {u : Option ℕ → ℂ → ι → ℂ} {g : Option ℕ → ℂ → X → ℂ}


namespace Family
variable {T} (h : Family T U u) (ht : Long T) (hu : ∀ n z, z ∈ U → Close T (u n z))
include h ht hu

/-- Analytic denominator.
Apply the scalar estimate to the unit input. -/
theorem denominator_regular (x₀ : X) :
    Regular U fun n z => denominator T x₀ (u n z) :=
  (Regular.const U 1).sub (h.scalar_regular ht hu (g := fun _ _ _ => 1)
    (fun _ => Regular.const _ _) (fun _ _ _ => unit_control T) one_pos.le x₀)

/-- Analytic numerator.
Both terms extend throughout the parameter domain. -/
theorem numerator_regular (hg : ∀ x, Regular U fun n z => g n z x)
    (hc : ∀ n z, z ∈ U → Control T (g n z) D) (hD : 0 ≤ D) (x₀ x : X) :
    Regular U fun n z => numerator T x₀ (u n z) (g n z) x :=
  ((h.denominator_regular ht hu x₀).mul (h.series_regular ht hu hg hc hD x₀ x)).add
    ((h.scalar_regular ht hu hg hc hD x₀).mul (h.series_regular ht hu (g := fun _ _ _ => 1)
      (fun _ => Regular.const _ _) (fun _ _ _ => unit_control T) one_pos.le x₀ x))

end Family

/-- Uniform numerator bound.
Only the original scale and the contraction factor enter. -/
theorem uniform_numerator (T : YoungStructure ψ X Y ι) (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ι → ℂ) (f : X → ℂ), Long T → Close T u → Control T f D →
      ∀ x₀ x, ‖numerator T x₀ u f x‖ ≤ K := by
  have hF := sub_pos.mpr (factor_range T).2
  let R := (1-factor T)⁻¹
  have hr : 0 < R := inv_pos.mpr hF
  refine ⟨(1+2*(R*1))*(R*D) + (2*(R*D))*(R*1),by positivity,?_⟩
  intro u f ht hu h x₀ x
  have hs := h.bound_series x₀ ht hu
  have hw := (unit_control T).bound_series x₀ ht hu
  have hb : ‖denominator T x₀ u‖ ≤ 1+2*(R*1) :=
    (norm_sub_le _ _).trans (add_le_add (norm_one (α := ℂ)).le (hu.size.bound hw x₀).2)
  unfold numerator
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hb (hs x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hu.size.bound hs x₀).2 (hw x) (norm_nonneg _) (by positivity))

/-- Transfer of a constant at the limiting parameter. -/
theorem constant (a : ℂ) (x : X) : transfer T (fun _ => 1) (fun _ => a) x = a := by
  simp only [transfer,one_mul]
  simpa using ((Complex.hasSum_ofReal.mpr (weights T x)).mul_right a).tsum_eq

/-- Centered series on constants.
All terms after the initial one vanish. -/
theorem constant_series (x₀ : X) (a : ℂ) (x : X) :
    series T x₀ (fun _ => 1) (fun _ => a) x = a := by
  unfold series
  rw [tsum_eq_single 0]
  · rfl
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hz (a : ℂ) : centered T x₀ (fun _ => 1) (fun _ => a) = (fun _ => 0) := by
    funext y
    rw [centered,constant,constant,sub_self]
  rw [iterate_succ_apply,hz,iterate_fixed (hz 0)]

/-- Limiting values.
At the origin the denominator vanishes while the
numerator retains the constant input. -/
theorem origin (x₀ : X) (a : ℂ) :
    denominator T x₀ (fun _ => 1) = 0 ∧
      ∀ x, numerator T x₀ (fun _ => 1) (fun _ => a) x = a := by
  have hc (a : ℂ) : series T x₀ (fun _ => 1) (fun _ => a) = (fun _ => a) :=
    funext (constant_series T x₀ a)
  simp [denominator,numerator,scalar,hc,constant]

end
end Flows.Framework.YoungStructure.Obstruction
