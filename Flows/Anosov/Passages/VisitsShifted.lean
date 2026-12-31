module

public import Flows.Anosov.Passages.TransverseFormula

/-! # Coordinates of a strong unstable arc -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {D : Set Coordinates} {m : Measure (ℝ × ℝ)}

/-- Strong unstable coordinates.
Use the strong unstable origin at each pair of labels. -/
def strong (R : Heights A b) (z : Coordinates) :=
  A.act z.2 (R.oU z.1.1 z.1.2)

/-- Measurable extension.
Extend the strong unstable coordinates off the rectangle. -/
theorem strong_extension (R : Heights A b) :
    ∃ g : Coordinates → M, Measurable g ∧
      EqOn g (strong R) ((R.I ×ˢ R.J) ×ˢ univ) := by
  classical
  obtain ⟨f,hf,he⟩ := (measurable_origins R).1
  let k := b.target.piecewise b.symm (fun _ => disk b (R.a,R.d))
  have hk : Measurable k :=
    b.symm.continuousOn.measurable_piecewise continuousOn_const b.open_target.measurableSet
  let g (z : Coordinates) := A.act (z.2+f z.1) (k (z.1,0))
  have hg : Measurable g := A.joint.measurable.comp
    ((measurable_snd.add (hf.comp measurable_fst)).prodMk
      (hk.comp (measurable_fst.prodMk measurable_const)))
  refine ⟨g,hg,?_⟩
  intro z hz
  unfold g strong Heights.oU
  rw [A.add,he hz.1]
  simp only [k,piecewise_eq_of_mem _ _ _ (R.target _ hz.1),Function.uncurry,disk]

omit [BorelSpace M] in
/-- Lower measure bound.
Compare the pushforward of the restricted product with the box measure. -/
theorem strong_lower (R : Heights A b) (h : InBox μ b m)
    (hd : MeasurableSet D) (hl : MapsTo Prod.fst D (R.I ×ˢ R.J))
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) D b.target)
    {g : Coordinates → M} (hg : Measurable g) (he : EqOn g (strong R) D) :
    ((m.prod volume).restrict D).map g ≤ μ.restrict (strong R '' D) := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.map_apply hg hs,Measure.restrict_apply (hs.preimage hg),
    Measure.restrict_apply hs,← (h.strong R ((hs.preimage hg).inter hd)
      (hl.mono_left inter_subset_right)).1 (ht.mono_left inter_subset_right)]
  apply measure_mono
  rintro x ⟨z,⟨hz,hz'⟩,rfl⟩
  exact ⟨show strong R z ∈ S by rw [← he hz']; exact hz,mem_image_of_mem _ hz'⟩


end Flows.Anosov.Visits
