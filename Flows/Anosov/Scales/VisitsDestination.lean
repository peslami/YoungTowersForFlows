module

public import Flows.Anosov.Scales.VisitsShiftWindow

/-! # Weight bound at the second label -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
open Records
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {I Z : Set ℝ}
    {d B C : ℝ} {w : ℝ → ℝ}

/-- Incoming density.
Integrate over the comparison interval around a fixed destination. -/
theorem destination (hd : 0 < d) (hZ : MeasurableSet Z)
    (hi : ∀ x ∈ Z, Icc (x-2*d) (x+4*d) ⊆ I) (hb : 0 < B)
    (hg : ∀ x ∈ Z, ∀ v ∈ interval d x, 0 < ν.real (window d v) ∧
      (ν (interval d x))⁻¹ ≤ ENNReal.ofReal (B / ν.real (window d v)))
    (hw : Integrable w ν) (hs : Integrable (fun x => w x ^ 2) ν) (hn : ∀ᵐ x ∂ν, 0 ≤ w x)
    {v : ℝ} (hv : 0 < w v)
    (hh : window d v ⊆ I →
      (∫ x in window d v, w x ^ 2 ∂ν) ≤ C * w v ^ 2 * ν.real (window d v)) :
    (∫⁻ x, coefficient ν d x v ∂initialWeight ν w Z) ≤ ENNReal.ofReal (B*(C+1)*w v) := by
  have hz : ∀ᵐ x ∂initialWeight ν w Z, x ∈ Z :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hZ)
  by_cases h : ∃ x ∈ Z, v ∈ interval d x
  · obtain ⟨x,hx,hv'⟩ := h
    let Q := window d v
    have hQ : MeasurableSet Q := measurableSet_Icc
    have hp : 0 < ν.real Q := (hg x hx v hv').1
    have hg' := weight_integral hw hs hv (hh (window_labels hd (hi x hx) hv').2.2)
    let W := ENNReal.ofReal (B / ν.real Q)
    have h' : (∫⁻ u, coefficient ν d u v ∂initialWeight ν w Z) ≤
        ∫⁻ u, Q.indicator (fun _ => W) u ∂initialWeight ν w Z := by
      apply lintegral_mono_ae
      filter_upwards [hz] with u hu
      by_cases hvu : v ∈ interval d u
      · have hq : u ∈ Q := (window_labels hd (hi u hu) hvu).1
        rw [coefficient,indicator_of_mem hvu,indicator_of_mem hq]
        exact (hg u hu v hvu).2
      rw [coefficient,indicator_of_notMem hvu]
      exact bot_le
    rw [lintegral_indicator hQ,setLIntegral_const,initial_apply hQ hw hn] at h'
    have h₁ : (∫ u in Q ∩ Z, w u ∂ν) ≤ ∫ u in Q, w u ∂ν :=
      setIntegral_mono_set hw.integrableOn (ae_restrict_of_ae hn)
        (Filter.Eventually.of_forall fun _ hx => hx.1)
    refine h'.trans ?_
    unfold W
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (h₁.trans hg') (by positivity : 0 ≤ B/ν.real Q)).trans_eq ?_
    change B / ν.real Q * ((C+1)*w v * ν.real Q) = _
    field_simp
  have he : (fun u => coefficient ν d u v) =ᵐ[initialWeight ν w Z] fun _ => 0 := by
    filter_upwards [hz] with u hu
    exact indicator_of_notMem (fun h' => h ⟨u,hu,h'⟩) _
  rw [lintegral_congr_ae he,lintegral_zero]
  exact bot_le

/-- Destination mass.
Apply the density bound on any measurable target set. -/
theorem destination_mass (hd : 0 < d) (hZ : MeasurableSet Z)
    (hi : ∀ x ∈ Z, Icc (x-2*d) (x+4*d) ⊆ I) (hb : 0 < B)
    (hg : ∀ x ∈ Z, ∀ v ∈ interval d x, 0 < ν.real (window d v) ∧
      (ν (interval d x))⁻¹ ≤ ENNReal.ofReal (B / ν.real (window d v)))
    (hw : Integrable w ν) (hs : Integrable (fun x => w x ^ 2) ν)
    (hn : ∀ᵐ x ∂ν, 0 < w x) (hc : 0 ≤ C)
    (hh : ∀ᵐ v ∂ν, window d v ⊆ I →
      (∫ x in window d v, w x ^ 2 ∂ν) ≤ C * w v ^ 2 * ν.real (window d v))
    {E : Set ℝ} (he : MeasurableSet E) :
    (∫⁻ x, slice ν d x E ∂initialWeight ν w Z) ≤
      ENNReal.ofReal (B*(C+1) * ∫ v in E, w v ∂ν) := by
  have hn' : ∀ᵐ x ∂ν, 0 ≤ w x := hn.mono fun _ hx => hx.le
  have hiw : IsFiniteMeasure (initialWeight ν w Z) :=
    ⟨by rw [initial_apply MeasurableSet.univ hw hn']; exact ENNReal.ofReal_lt_top⟩
  rw [incoming he,ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hw.integrableOn (ae_restrict_of_ae hn'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_of_ae hh] with v hv hh'
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact destination hd hZ hi hb hg hw hs hn' hv hh'

end Flows.Anosov.Visits.Shift
