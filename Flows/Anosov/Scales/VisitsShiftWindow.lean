module

public import Flows.Anosov.Scales.VisitsIncoming
public import Flows.Anosov.Passages.TransverseIntervals

/-! # Comparison near a destination -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {I Z : Set ℝ} {d v x : ℝ}

/-- Comparison interval.
Extend two scale lengths on each side. -/
def window (d v : ℝ) := Icc (v-2*d) (v+2*d)

/-- Containing the contributing labels.
Locate both the starting point and its translated interval. -/
theorem window_labels (hd : 0 < d) (hx : Icc (x-2*d) (x+4*d) ⊆ I)
    (hv : v ∈ interval d x) :
    x ∈ window d v ∧ interval d x ⊆ window d v ∧ window d v ⊆ I := by
  obtain ⟨h₁,h₂⟩ := hv
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · exact Icc_subset_Icc (by linarith) (by linarith)
  exact (Icc_subset_Icc (by linarith) (by linarith)).trans hx

/-- Reciprocal mass estimate.
Compare the lengths and use the lower power bound. -/
theorem reciprocal (h : IntervalBounds ν I) :
    ∃ B > (0:ℝ), ∀ d > (0:ℝ), ∀ x, Icc (x-2*d) (x+4*d) ⊆ I →
      ∀ v ∈ interval d x,
      0 < ν.real (interval d x) ∧ 0 < ν.real (window d v) ∧
      (ν (interval d x))⁻¹ ≤ ENNReal.ofReal (B / ν.real (window d v)) := by
  obtain ⟨A,_,c,_,_,_,hc,_,g⟩ := h
  let k := c * ((1:ℝ)/4)^A
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k⁻¹,by positivity,?_⟩
  intro d hd x hx v hv
  obtain ⟨_,hs,hi⟩ := window_labels hd hx hv
  have hn : (interior (interval d x)).Nonempty := by
    rw [interval,interior_Icc]
    exact nonempty_Ioo.mpr (by linarith)
  obtain ⟨hp,hl,_⟩ := g (interval d x) (window d v) ordConnected_Icc ordConnected_Icc hs hi hn
  have hq : 0 < ν.real (window d v) := hp.trans_le (measureReal_mono hs)
  have he : volume.real (interval d x) / volume.real (window d v) = 1/4 := by
    rw [interval,window,volume_real_Icc_of_le (by linarith),volume_real_Icc_of_le (by linarith)]
    field_simp
    ring
  rw [he] at hl
  have hr : k * ν.real (window d v) ≤ ν.real (interval d x) := (le_div_iff₀ hq).mp hl
  have hr' := ENNReal.toReal_pos_iff.mp hp
  refine ⟨hp,hq,?_⟩
  rw [← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hr'.1.ne') ENNReal.ofReal_ne_top,
      ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),div_eq_mul_inv,← mul_inv]
  change (ν.real (interval d x))⁻¹ ≤ _
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hr

end Flows.Anosov.Visits.Shift
