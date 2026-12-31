module

public import Flows.Anosov.Passages.TransverseArcs
public import Flows.Anosov.Passages.PassagePair

/-! # Flow strips in adapted coordinates -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {m : Measure (ℝ × ℝ)} {b : Chart M}
    {S : Set Coordinates} {D : Set (ℝ × ℝ)} {r : ℝ}

/-- Transverse measure in a box.
Use Lebesgue measure in the time coordinate on every Borel subset of the chart target. -/
def InBox (μ : Measure M) (b : Chart M) (m : Measure (ℝ × ℝ)) :=
  ∀ S ⊆ b.target, MeasurableSet S → μ (b.symm '' S) = (m.prod volume) S

/-- Measurable chart image.
Apply the inverse chart to describe the Borel image. -/
theorem image_meas {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : OpenPartialHomeomorph X Y)
    {B : Set X} (hb : B ⊆ e.source) (hB : MeasurableSet B) :
    MeasurableSet (e '' B) := by
  classical
  rcases isEmpty_or_nonempty X with hx | hn
  · have he : B = ∅ := eq_empty_of_isEmpty B
    simp [he]
  obtain ⟨x⟩ := hn
  have hm : Measurable (e.target.piecewise e.symm (fun _ => x)) :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have he : e '' B = e.target ∩ (e.target.piecewise e.symm (fun _ => x)) ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.map_source (hb hz),by simp [e.map_source (hb hz),e.left_inv (hb hz),hz]⟩
    rintro ⟨hy,hm'⟩
    exact ⟨e.symm y,by simpa [hy] using hm',e.right_inv hy⟩
  rw [he]
  exact e.open_target.measurableSet.inter (hB.preimage hm)

/-- Mass of a time strip.
Integrate the common length of the vertical sections against the transverse measure. -/
theorem strip_mass (m : Measure (ℝ × ℝ)) (hs : MeasurableSet S) (hd : MeasurableSet D)
    (hin : ∀ z ∈ D, ∃ a : ℝ, Prod.mk z ⁻¹' S = Ioo a (a+r))
    (hout : ∀ z ∉ D, Prod.mk z ⁻¹' S = ∅) :
    (m.prod volume) S = m D * ENNReal.ofReal r := by
  rw [Measure.prod_apply hs]
  have he : (fun z => volume (Prod.mk z ⁻¹' S)) =
      D.indicator (fun _ => ENNReal.ofReal r) := by
    funext z
    by_cases hz : z ∈ D
    · obtain ⟨a,ha⟩ := hin z hz
      rw [ha,Real.volume_Ioo,add_sub_cancel_left,indicator_of_mem hz]
    rw [hout z hz,measure_empty,indicator_of_notMem hz]
  rw [he,lintegral_indicator hd,setLIntegral_const,mul_comm]

end Flows.Anosov.Transverse
