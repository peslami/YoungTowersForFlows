module

public import Flows.Framework.Mixing.MixingReduction

/-! # From unit Lipschitz tests to Hölder tests on unit orbit segments -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}

omit [MeasurableSpace M] in
/-- Test normalization. A common bound on the
two Lipschitz norms costs a factor of two. -/
theorem HolderControl.unit (h : HolderControl g 1 L) (hl : 0 < L) :
    UnitLip (fun x => g x / (2*L)) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,fun x => ?_,fun x y => ?_⟩
  · rw [abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)]
    have he := h.bound x
    rw [Real.norm_eq_abs] at he
    linarith
  · rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)]
    have he := h.variation x y
    rw [Real.norm_eq_abs,Real.rpow_one] at he
    nlinarith

omit [MetricSpace M] in
/-- Scaling the squared difference. Both phase
observations are divided by the same positive constant. -/
theorem orbit_scale (ψ : BorelFlow M) (g : M → ℝ) (p q : M) (a b : ℝ) (hl : 0 < L) :
    orbitDifference ψ (fun x => g x / L) p q a b = orbitDifference ψ g p q a b / L^2 := by
  simp only [orbitDifference,← sub_div,abs_div,abs_of_pos hl,div_pow,integral_div]

variable [BorelSpace M]

/-- Finite squared difference. A bounded test
has integrable squared difference on any unit interval. -/
theorem HolderControl.orbit_integrable (h : HolderControl f β K) (hb : 0 < β)
    (ψ : BorelFlow M) (p q : M) (a b : ℝ) :
    IntegrableOn (fun s => |f (ψ.act (s+a) p) - f (ψ.act (s+b) q)| ^ 2) (Ico (0:ℝ) 1) := by
  have hm (x : M) (t : ℝ) : Measurable fun s => f (ψ.act (s+t) x) :=
    (h.continuous hb).measurable.comp (ψ.measurable.comp
      ((measurable_id.add measurable_const).prodMk measurable_const))
  apply (integrableOn_const (s := Ico (0:ℝ) 1) (C := (K+K)^2)
    (by simp [Real.volume_Ico])).mono'
    ((continuous_abs.measurable.comp ((hm p a).sub (hm q b))).pow_const _).aestronglyMeasurable
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add (by simpa using h.bound _) (by simpa using h.bound _))

/-- Orbit approximation. The square of the
uniform approximation error is integrated over length one. -/
theorem orbit_compare (hf : HolderControl f β K) (hb : 0 < β)
    (hg : HolderControl g 1 L) (he : ∀ x, |f x - g x| ≤ δ)
    (ψ : BorelFlow M) (p q : M) (a b : ℝ) :
    orbitDifference ψ f p q a b ≤ 8 * δ^2 + 2 * orbitDifference ψ g p q a b := by
  have hi := hf.orbit_integrable hb ψ p q a b
  have hj := hg.orbit_integrable one_pos ψ p q a b
  have hc : IntegrableOn (fun _ => 8 * δ^2) (Ico (0:ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hu (x z) : |f x - f z|^2 ≤ 8 * δ^2 + 2 * |g x - g z|^2 := by
    have hv : |f x - f z| ≤ 2*δ + |g x - g z| := by
      have hx := he x
      have hz := he z
      rw [abs_sub_comm] at hz
      linarith only [hx,hz,abs_sub_le (f x) (g x) (f z),abs_sub_le (g x) (g z) (f z)]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hv 2,sq_nonneg (2*δ - |g x - g z|)]
  refine (integral_mono hi (hc.add (hj.const_mul 2)) (fun s => hu _ _)).trans_eq ?_
  simp only [Pi.add_apply,integral_add hc (hj.const_mul 2),integral_const_mul,orbitDifference]
  simp [Measure.real,Real.volume_Ico]

end Flows.Framework
