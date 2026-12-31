module

public import Flows.Framework.Profiles.Amplitudes

/-! # Uniform bounds and translations of amplitudes -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
variable [MetricSpace X]

/-- Amplitude translation.
Translating the same amount on every fiber preserves both norm bounds. -/
theorem Profile.Amplitude.shift (h : u.Amplitude γ R) (v : ℝ) :
    (u.shift v).Amplitude γ (R+|v|) := by
  obtain ⟨hs,A,B,ha,hb,he,hu,hf⟩ := h
  exact ⟨Profile.shift_support hs v,A,B,ha,hb,he,
    fun x => (hu x).translated (a := v) (Eventually.of_forall fun _ => rfl),
    fun x z => (hf x z).translated (a := v) (Eventually.of_forall fun _ => rfl)⟩

variable [MeasurableSpace Y] [MeasurableSpace M]

/-- Amplitude observation.
At each fixed future use the height integral bound, then integrate
against the normalized future measure. -/
theorem Profile.Amplitude.observe (h : u.Amplitude γ R) (hr : 0 < R)
    (ψ : BorelFlow M) {o : X × Y → M} (ho : Measurable o)
    {ν : Measure X} (hn : ν univ = 1) (t : ℝ) {g : M → ℝ}
    (hg : Measurable g) (hl : 0 ≤ L) (hb : ∀ p, |g p| ≤ L) :
    |u.observe ψ o ν t g| ≤ Real.sqrt (2*R) * L := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  have he (x : X) : ‖∫ s, u.contribution ψ o t g x s‖ ≤ Real.sqrt (2*R)*L := by
    have hi := ((h.height x).integral (u.slice x) one_pos (le_max_left 1 R)
      (fun s ha => h.1 x s ((le_max_right _ R).trans ha))).1
    have hj := (h.height x).unit_integral (u.slice x) hr (h.1 x)
    have hv := hi.abs.mul_const L
    have hm : Measurable (u.contribution ψ o t g x) :=
      (u.measurable_contribution ψ ho t hg).comp (measurable_const.prodMk measurable_id)
    have hf (s) : ‖u.contribution ψ o t g x s‖ ≤ |u.value x s| * L := by
      rw [Real.norm_eq_abs,contribution,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    have hu := hv.mono' hm.aestronglyMeasurable (Eventually.of_forall hf)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hu.norm hv hf).trans ?_)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hj hl
  rw [← Real.norm_eq_abs]
  simpa only [Profile.observe,Profile.contribution,Measure.real,hn,ENNReal.toReal_one,mul_one,one_mul] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => ∫ s, u.contribution ψ o t g x s)
      (Eventually.of_forall he))

end
end Flows.Framework
