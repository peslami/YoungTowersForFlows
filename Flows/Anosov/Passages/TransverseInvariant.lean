module

public import Flows.Anosov.Passages.TransverseFixedStrip
public import Flows.Anosov.Equilibrium.Variational

/-! # Time translation in a box -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {b : Chart M} {S : Set Coordinates}

/-- Coordinate measure.
Push the original measure restricted to the chart source into coordinates. -/
def coordinateMeasure (μ : Measure M) (b : Chart M) := (μ.restrict b.source).map b

/-- Reading a coordinate set.
Use invertibility within the chart for Borel subsets of the target. -/
theorem coordinate_read (μ : Measure M) (hs : S ⊆ b.target) (hm : MeasurableSet S) :
    coordinateMeasure μ b S = μ (b.symm '' S) := by
  rw [coordinateMeasure,Measure.map_apply_of_aemeasurable
    (b.continuousOn.aemeasurable b.open_source.measurableSet) hm,
    Measure.restrict_apply' b.open_source.measurableSet]
  congr 1
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨_,hp,b.left_inv hq⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨by rw [mem_preimage,b.right_inv (hs hz)]; exact hz,b.map_target (hs hz)⟩

/-- Concentration in the chart.
The image of the source lies in the chart target. -/
theorem coordinate_target (μ : Measure M) (b : Chart M) :
    ∀ᵐ z ∂coordinateMeasure μ b, z ∈ b.target := by
  rw [coordinateMeasure]
  exact (ae_map_iff (b.continuousOn.aemeasurable b.open_source.measurableSet) b.open_target.measurableSet).mpr
    ((ae_restrict_mem b.open_source.measurableSet).mono fun _ hp => b.map_source hp)

/-- Translation within the chart.
Compare initial and final restrictions using invariance of the flow measure. -/
theorem translate [ChartedSpace Space M] {A : Flow M} (hb : A.Adapted b)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    {D : Set (ℝ × ℝ)} {I : Set ℝ} (he : b.target = D ×ˢ I) (hi : MeasurableSet I)
    (hs : S ⊆ b.target) (hm : MeasurableSet S) (t : ℝ) :
    coordinateMeasure μ b {z | z ∈ S ∧ z.2+t ∈ I} =
    coordinateMeasure μ b {z | z ∈ b.target ∧ (z.1,z.2-t) ∈ S} := by
  let L : Set Coordinates := {z | z ∈ S ∧ z.2+t ∈ I}
  let R : Set Coordinates := {z | z ∈ b.target ∧ (z.1,z.2-t) ∈ S}
  have hl : MeasurableSet L := hm.inter (hi.preimage (measurable_snd.add_const t))
  have hr : MeasurableSet R := b.open_target.measurableSet.inter
    (hm.preimage (measurable_fst.prodMk (measurable_snd.sub_const t)))
  have hu : L ⊆ b.target := fun _ h => hs h.1
  have hv : R ⊆ b.target := fun _ h => h.1
  have hg (z : Coordinates) (hz : z ∈ b.target) (hy : (z.1,z.2+t) ∈ b.target) :
      A.act t (b.symm z) = b.symm (z.1,z.2+t) := by
    rw [hb.2.2.2.1 _ _ hy,hb.2.2.2.1 z.1 z.2 hz,A.add,add_comm]
  have hh : A.act t '' (b.symm '' L) = b.symm '' R := by
    ext p
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hy : (z.1,z.2+t) ∈ b.target := by
        have hx := hu hz
        rw [he] at hx ⊢
        exact ⟨hx.1,hz.2⟩
      exact ⟨_,⟨hy,by simpa only [add_sub_cancel_right] using hz.1⟩,(hg z (hu hz) hy).symm⟩
    rintro ⟨z,hz,rfl⟩
    have hy : (z.1,z.2-t) ∈ L := by
      have hx := hv hz
      rw [he] at hx
      exact ⟨hz.2,by simpa only [sub_add_cancel] using hx.2⟩
    refine ⟨_,⟨_,hy,rfl⟩,?_⟩
    simpa only [sub_add_cancel] using hg _ (hu hy) (by simpa only [sub_add_cancel] using hv hz)
  rw [coordinate_read μ hu hl,coordinate_read μ hv hr,← hh]
  exact (image_act (ht t) (image_meas b.symm hu hl)).2.symm

end Flows.Anosov.Transverse
