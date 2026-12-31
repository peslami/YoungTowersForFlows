module

public import Flows.Framework.Plaques.ScalarProfile

/-! # Real coordinates and complex amplitudes -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.ComplexProfile
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] {K γ R : ℝ}

/-- Modulus of a real height function.
Taking the modulus preserves the squared integral. -/
theorem abs_height {f : ℝ → ℝ} (h : HeightBound f K) :
    HeightBound (fun s => |f s|) K := by
  simpa only [HeightBound,sq_abs] using h

/-- Real embedding.
A real input gives a complex input on the same plaque. -/
def ofReal (v : Profile X Y) : ComplexProfile X Y where
  past := v.past
  value x s := v.value x s
  measurable := Complex.continuous_ofReal.measurable.comp v.measurable
  bounded := by
    obtain ⟨R,K,hr,hk,hs,h⟩ := v.bounded
    exact ⟨R,K,hr,hk,fun x s a => by simp [hs x s a],
      fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_height (h x)⟩

/-- Components of a real input.
The imaginary profile is the original input scaled by zero. -/
theorem ofReal_parts (v : Profile X Y) :
    (ofReal v).re = v ∧ (ofReal v).im = v.scale 0 := by
  refine ⟨rfl,?_⟩
  simp [im,part,ofReal,Profile.scale]

variable [MetricSpace X]

/-- Complex amplitude.
The height and future constants have a joint budget of one. -/
def Amplitude (u : ComplexProfile X Y) (γ R : ℝ) : Prop :=
  (∀ x s, R ≤ |s| → u.value x s = 0) ∧ ∃ A B : ℝ,
    0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ (∀ x, HeightBound (fun s => ‖u.value x s‖) A) ∧
    ∀ x z, HeightBound (fun s => ‖u.value x s - u.value z s‖) (B * dist x z ^ γ)

/-- Projected amplitudes.
The same pair of constants works in both coordinates. -/
theorem Amplitude.part {u : ComplexProfile X Y} (h : u.Amplitude γ R)
    (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) : (u.part p hp).Amplitude γ R := by
  have hm (x : X) : Measurable (u.value x) :=
    u.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hs,A,B,ha,hb,hab,hf,hv⟩ := h
  refine ⟨fun x s a => ?_,A,B,ha,hb,hab,fun x => project_height (hm x) (hf x) p hp,
    fun x y => ?_⟩
  · change p (u.value x s) = 0
    rw [hs x s a,map_zero]
  simpa only [ComplexProfile.part,Pi.sub_apply,map_sub] using
    project_height ((hm x).sub (hm y)) (hv x y) p hp

/-- Embedding an amplitude.
The real unit ball embeds in the complex unit ball. -/
theorem ofReal_amplitude {v : Profile X Y} (h : v.Amplitude γ R) :
    (ofReal v).Amplitude γ R := by
  obtain ⟨hs,A,B,ha,hb,hab,hf,hv⟩ := h
  refine ⟨fun x s a => by simp [ofReal,hs x s a],A,B,ha,hb,hab,fun x => ?_,fun x y => ?_⟩
  · simpa only [ofReal,Complex.norm_real,Real.norm_eq_abs] using abs_height (hf x)
  simpa only [ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
    abs_height (hv x y)

end
end Flows.Framework.ComplexProfile
