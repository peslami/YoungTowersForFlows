module

public import Flows.Anosov.RelativeMotion.RelativeDiskMap
public import Flows.Anosov.RelativeMotion.RelativeSignedDisk

/-! # Comparing signed densities -/

@[expose] public section
open Set Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Visits Flows.Anosov.Flow Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U W : Passage.Box A} {V : Volume M}
    {B : MeasuredBox μ U} {C : MeasuredBox μ W} {D : SignedDisk V B} {E : SignedDisk V C}
    {a b c d : ℝ}

/-- Change of signed disks.
Specify the coordinate maps and their orientation signs. -/
structure DiskChange (D : SignedDisk V B) (E : SignedDisk V C) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  left : a < b
  low : c < d
  hor : Icc a b ⊆ Icc D.u D.v
  ver : Icc c d ⊆ Icc D.w D.z
  f : ℝ → ℝ
  g : ℝ → ℝ
  σ : ℝ
  τ : ℝ
  fst : SideOrder f (Icc a b) σ
  snd : SideOrder g (Icc c d) τ
  cf : ContinuousOn f (Icc a b)
  cg : ContinuousOn g (Icc c d)
  mf : MapsTo f (Icc a b) (Icc E.u E.v)
  mg : MapsTo g (Icc c d) (Icc E.w E.z)
  sign : diskSign V U = σ * τ * diskSign V W
  T : ℝ
  project : ∀ z ∈ Icc a b ×ˢ Icc c d, disk U.b z ∈ U.outerBox ∧ U.b (disk U.b z) = (z,0) ∧
    A.act T (disk U.b z) ∈ W.outerBox ∧
      (W.b (A.act T (disk U.b z))).1 = Prod.map f g z
  transport : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc c d, ∀ t ∈ Icc c d,
    (A.coefficients U.b).time x y z t = (A.coefficients W.b).time (f x) (f y) (g z) (g t)

/-- Integral over the image.
Track both signs in the circuit formula. -/
theorem DiskChange.image_integral (H : DiskChange D E)
    (hab : a < b) (hcd : c < d) (hi : Icc a b ⊆ Icc H.a H.b) (hj : Icc c d ⊆ Icc H.c H.d) :
    (∫ p in Icc a b ×ˢ Icc c d, D.f p ∂B.m) =
      ∫ p in Prod.map H.f H.g '' (Icc a b ×ˢ Icc c d), E.f p ∂C.m := by
  have ha := hi (left_mem_Icc.mpr hab.le)
  have hb := hi (right_mem_Icc.mpr hab.le)
  have hc := hj (left_mem_Icc.mpr hcd.le)
  have hd := hj (right_mem_Icc.mpr hcd.le)
  obtain ⟨hf,hf'⟩ := H.fst.range H.cf hi hab
  obtain ⟨hg,hg'⟩ := H.snd.range H.cg hj hcd
  have hF := (H.mf.mono_left hi).image_subset
  have hG := (H.mg.mono_left hj).image_subset
  rw [hf'] at hF
  rw [hg'] at hG
  rw [prodMap_image_prod,hf',hg',← E.time _ _ _ _ hf hg hF hG,
    ← D.time a b c d hab hcd (hi.trans H.hor) (hj.trans H.ver),
    H.transport _ ha _ hb _ hc _ hd,H.sign,
    ← SideOrder.time _ H.fst H.snd ha hb hc hd hab hcd]
  ring

variable [BorelSpace M]

/-- Transport on each cell.
Transfer the restricted transverse measure. -/
theorem DiskChange.map (H : DiskChange D E) (ht : MeasurePreserving (A.act H.T) μ μ)
    (hi : Icc a b ⊆ Icc H.a H.b) (hj : Icc c d ⊆ Icc H.c H.d) :
    Measure.map (Prod.map H.f H.g) (B.m.restrict (Icc a b ×ˢ Icc c d)) =
      C.m.restrict (Prod.map H.f H.g '' (Icc a b ×ˢ Icc c d)) := by
  have h := prod_mono hi hj
  exact disk_map U W B.inside C.inside ht (measurableSet_Icc.prod measurableSet_Icc)
    ((H.cf.prodMap H.cg).mono h) ((H.fst.inj.prodMap H.snd.inj).mono h)
    (fun z hz => H.project z (h hz))

/-- Agreement almost everywhere.
Use uniqueness from equality on closed cells. -/
theorem DiskChange.agree (H : DiskChange D E) (ht : MeasurePreserving (A.act H.T) μ μ) :
    D.f =ᵐ[B.m.restrict (Icc H.a H.b ×ˢ Icc H.c H.d)] E.f ∘ Prod.map H.f H.g := by
  have hc := H.cf.prodMap H.cg
  refine eq_on_closed_cells B H.left H.low (H.hor.trans D.hor) (H.ver.trans D.ver)
    D.integrable.integrableOn ?_ ?_
  · apply (integrable_map_measure E.measurable.aestronglyMeasurable
      (hc.aemeasurable (measurableSet_Icc.prod measurableSet_Icc))).mp
    rw [H.map ht Subset.rfl Subset.rfl]
    exact E.integrable.integrableOn
  intro a b c d hab hcd hi hj
  rw [H.image_integral hab hcd hi hj,← H.map ht hi hj,
    integral_map ((hc.mono (prod_mono hi hj)).aemeasurable
      (measurableSet_Icc.prod measurableSet_Icc)) E.measurable.aestronglyMeasurable]
  rfl

end Flows.Anosov.Relative
