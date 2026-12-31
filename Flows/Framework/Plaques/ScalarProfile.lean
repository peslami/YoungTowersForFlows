module

public import Flows.Framework.Mixing.ScalarPair
public import Flows.Framework.Decay.CenteredDecay

/-! # Complex profiles on a fixed unstable plaque -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] {K α R : ℝ}

/-- Complex profile.
The squared height estimate uses the modulus at every future. -/
structure ComplexProfile (X Y : Type*) [MeasurableSpace X] where
  past : Y
  value : X → ℝ → ℂ
  measurable : Measurable (uncurry value)
  bounded : ∃ R K : ℝ, 1 ≤ R ∧ 0 < K ∧
    (∀ x s, R ≤ |s| → value x s = 0) ∧ ∀ x, HeightBound (fun s => ‖value x s‖) K

namespace ComplexProfile
variable {u : ComplexProfile X Y}

/-- Projection of a height bound.
Each real coordinate is a linear contraction. -/
theorem project_height {v : ℝ → ℂ} (hm : Measurable v)
    (h : HeightBound (fun s => ‖v s‖) K)
    (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) :
    HeightBound (fun s => p (v s)) K := by
  refine HeightBound.majorize (p.continuous.measurable.comp hm) h.2.1 (fun s => ?_) h.1 h.2.2
  exact sq_le_sq.mpr ((hp _).trans (le_abs_self _))

/-- Real coordinate profile.
Both coordinate profiles retain the past and the support radius. -/
def part (u : ComplexProfile X Y) (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) :
    Profile X Y where
  past := u.past
  value x s := p (u.value x s)
  measurable := p.continuous.measurable.comp u.measurable
  bounded := by
    obtain ⟨R,K,hr,hk,hs,h⟩ := u.bounded
    refine ⟨R,K,hr,hk,fun x s a => by rw [hs x s a,map_zero],fun x => ?_⟩
    exact project_height (u.measurable.comp (measurable_const.prodMk measurable_id)) (h x) p hp

/-- Real part. -/
def re (u : ComplexProfile X Y) := u.part Complex.reCLM Complex.abs_re_le_norm

/-- Imaginary part. -/
def im (u : ComplexProfile X Y) := u.part Complex.imCLM Complex.abs_im_le_norm

variable [MetricSpace X]

/-- Complex regularity.
Height shifts and future differences have the same exponent. -/
structure Regular (u : ComplexProfile X Y) (K α R : ℝ) : Prop where
  constant : 0 < K
  exponent : 0 < α ∧ α ≤ 1
  radius : 1 ≤ R
  support : ∀ x s, R ≤ |s| → u.value x s = 0
  height : ∀ x, HeightBound (fun s => ‖u.value x s‖) K
  translate : ∀ x v, |v| ≤ 1 →
    HeightBound (fun s => ‖u.value x s - u.value x (s-v)‖) (K * |v| ^ α)
  future : ∀ x z, HeightBound (fun s => ‖u.value x s - u.value z s‖) (K * dist x z ^ α)

/-- Real coordinate bounds.
The common height constant works for each projected profile. -/
theorem Regular.part (h : u.Regular K α R)
    (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) : (u.part p hp).Regular K α R := by
  have hm (x : X) : Measurable (u.value x) :=
    u.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨h.constant,h.exponent,h.radius,fun x s a => ?_,
    fun x => project_height (hm x) (h.height x) p hp,fun x v a => ?_,fun x y => ?_⟩
  · change p (u.value x s) = 0
    rw [h.support x s a,map_zero]
  · simpa only [ComplexProfile.part,Pi.sub_apply,map_sub,comp_apply,id_eq] using project_height
      ((hm x).sub ((hm x).comp (measurable_id.sub measurable_const))) (h.translate x v a) p hp
  · simpa only [ComplexProfile.part,Pi.sub_apply,map_sub,comp_apply,id_eq] using project_height ((hm x).sub (hm y)) (h.future x y) p hp

end ComplexProfile
end
end Flows.Framework
