module

public import Flows.Anosov.Scales.VisitsShiftImages
public import Flows.Anosov.Scales.VisitsDestination

/-! # Both ordered images in the one-sided case -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
open Records
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {I Z E : Set ℝ}
    {d B C κ m : ℝ} {w : ℝ → ℝ}

/-- Unit multiplier.
Separate the threshold one from larger thresholds. -/
theorem unit_threshold {a r U : ℝ≥0∞} (hm : 1 ≤ m) (ha : a ≤ U)
    (hr : r ≤ if m ≤ 1 then a else 0) :
    ENNReal.ofReal (m^κ) * r ≤ U := by
  rcases eq_or_lt_of_le hm with he|he
  · subst m
    simpa using hr.trans (by simpa using ha : (if (1:ℝ) ≤ 1 then a else 0) ≤ U)
  simp [not_le_of_gt he] at hr
  simp [hr]

/-- Image bounds.
Combine the four masses using the destination estimate. -/
theorem images (hd : 0 < d) (hZ : MeasurableSet Z)
    (hi : ∀ x ∈ Z, Icc (x-2*d) (x+4*d) ⊆ I) (hb : 0 < B)
    (hg : ∀ x ∈ Z, ∀ v ∈ interval d x, 0 < ν.real (window d v) ∧
      (ν (interval d x))⁻¹ ≤ ENNReal.ofReal (B / ν.real (window d v)))
    (hw : Integrable w ν) (hs : Integrable (fun x => w x ^ 2) ν)
    (hn : ∀ᵐ x ∂ν, 0 < w x) (hc : 0 ≤ C)
    (hh : ∀ᵐ v ∂ν, window d v ⊆ I →
      (∫ x in window d v, w x ^ 2 ∂ν) ≤ C * w v ^ 2 * ν.real (window d v))
    (he : MeasurableSet E) (hm : 1 ≤ m) (κ : ℝ) :
    let μ := displacementJoint ν Z w (triples ν d)
    let K := 1 + 2*(1 + B*(C+1))
    ImageBound (firstImage μ) E m κ K (∫ v in E, w v ∂ν) ∧
    ImageBound (secondImage μ) E m κ K (∫ v in E, w v ∂ν) := by
  intro μ K
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_masses (ν := ν) (d := d) (Z := Z) (w := w) he m
  have hn' : ∀ᵐ x ∂ν, 0 ≤ w x := hn.mono fun _ hx => hx.le
  let U := ∫ v in E, w v ∂ν
  have hu : 0 ≤ U := integral_nonneg_of_ae (ae_restrict_of_ae hn')
  have ha : initialWeight ν w Z E ≤ ENNReal.ofReal U := by
    rw [initial_apply he hw hn']
    exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set hw.integrableOn
      (ae_restrict_of_ae hn') (Filter.Eventually.of_forall fun _ hx => hx.1))
  let L := 1+B*(C+1)
  have hl : 0 ≤ L := by unfold L; positivity
  have he' : ENNReal.ofReal U ≤ ENNReal.ofReal (L*U) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hu (by unfold L; simp; positivity))
  have he'' : ENNReal.ofReal (L*U) ≤ ENNReal.ofReal ((1+L)*U) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hd' := destination_mass hd hZ hi hb hg hw hs hn hc hh he
  have hg' : ENNReal.ofReal (B*(C+1)*U) ≤ ENNReal.ofReal (L*U) :=
    ENNReal.ofReal_le_ofReal (by unfold L; nlinarith)
  exact ⟨combine_masses hl hu (h₁.trans (ha.trans (he'.trans he'')))
    (unit_threshold hm (ha.trans he') h₃),
    combine_masses hl hu (h₂.trans (ha.trans (he'.trans he'')))
      (unit_threshold hm (hd'.trans hg') h₄.le)⟩

end Flows.Anosov.Visits.Shift
