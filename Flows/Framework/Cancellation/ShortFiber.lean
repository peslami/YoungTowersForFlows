module

public import Flows.Framework.Cancellation.ShortClocks
public import Flows.Framework.Cancellation.ShortLine
public import Flows.Framework.Plaques.HeightVariation

/-! # Variation of the transferred entry before integration -/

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
variable {r A : ℝ}

/-- Origin at the initial entry.
The final past fixes the height origin. The integration past
determines the preceding time and the inverse branch. -/
def shortOrigin (n : ℕ) (p : ℕ → ι) (x : X) (y : ℕ → ι) :=
  T.B.shift x (V.π p) - preceding (T := T) n (x,y)

/-- Integrand on the common past space.
Include the conditional density in the profile before comparing
two different futures. -/
def shortFiber (v : X → ℝ → ℝ) (n : ℕ) (p : ℕ → ι) (x : X) (y : ℕ → ι) (s : ℝ) :=
  V.E.H x y * v ((backward T.B)^[n] (x,y)).1 (s - V.shortOrigin n p x y)

/-- Joint measurability at a fixed future.
The terminal height change is a constant for fixed future
and fixed final past. -/
theorem measurable_shortFiber (hv : Measurable (uncurry v)) (n : ℕ) (p : ℕ → ι) (x : X) :
    Measurable (uncurry (V.shortFiber v n p x)) := by
  have he : uncurry (V.shortFiber v n p x) = fun z : (ℕ → ι) × ℝ =>
      V.E.H x z.1 * uncurry v ((stableReturn T n ((x,z.1),z.2-T.B.shift x (V.π p))).1.1,
        (stableReturn T n ((x,z.1),z.2-T.B.shift x (V.π p))).2) := by
    funext z
    simp only [uncurry,shortFiber,shortOrigin,stableReturn,sub_sub_eq_add_sub]
    congr 2
    ring
  rw [he]
  exact (V.E.measurable.comp (measurable_const.prodMk measurable_fst)).mul
    ((hv.comp (V.return_projection n).measurable).comp
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.sub measurable_const)))

/-- Separation of the two height origins.
Add the changes in the terminal shift and the preceding time. -/
theorem shortOrigin_gap (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (n : ℕ) (p : ℕ → ι) (x z : X) (y : ℕ → ι) :
    |V.shortOrigin n p x y - V.shortOrigin n p z y| ≤ 3*T.C*dist x z ^ γ := by
  rw [shortOrigin,shortOrigin,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (shift_holder hg hz x z (V.π p))
    (preceding_holder hg hz n x z y)).trans_eq (by ring))

/-- Entry variation before the density factor.
Separate the change of the inverse future from the translation
of the second profile along its height line. -/
theorem short_origin_variation (hv : EntryEstimates T v γ C r)
    (hc : 0 ≤ C) (hr : 0 < r) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (n : ℕ) (p : ℕ → ι) (x z : X) (y : ℕ → ι) :
    let F := fun u s => v ((backward T.B)^[n] (u,y)).1 (s - V.shortOrigin n p u y)
    HeightBound (fun s => F x s - F z s) (2*(1+3*T.C)*(C/r)*dist x z ^ γ) := by
  intro F
  let X₀ := ((backward T.B)^[n] (x,y)).1
  let Z₀ := ((backward T.B)^[n] (z,y)).1
  let b := V.shortOrigin n p x y
  let d := V.shortOrigin n p z y
  have hb : HeightBound (fun s => v X₀ (s-b) - v Z₀ (s-b)) (C/r * dist x z ^ γ) :=
    ((hv.regular.2.2 X₀ Z₀).mono (mul_le_mul_of_nonneg_left
      (backward_holder hg n x z y) (by positivity))).translated (a := b)
        (Eventually.of_forall fun _ => rfl)
  have hd := (TranslateBounds.of_derivative (hv.height Z₀)
    (hv.regular.1 Z₀) (hv.regular.2.1 Z₀)).origins b d
  have hm (u : X) (t : ℝ) : Measurable (fun s => v u (s-t)) :=
    (hv.regular.1 u).continuous.measurable.comp (measurable_id.sub measurable_const)
  have he : |b-d| ≤ 3*T.C * dist x z ^ γ := V.shortOrigin_gap hg hz n p x z y
  have hw := hb.add_bound hd ((hm X₀ b).sub (hm Z₀ b)) ((hm Z₀ b).sub (hm Z₀ d))
    (A := 2*(1+3*T.C)*(C/r)*dist x z ^ γ)
    (by linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ C/r by positivity)])
  simp only [sub_add_sub_cancel] at hw
  exact hw

end
end Flows.Framework.YoungStructure.Realization
