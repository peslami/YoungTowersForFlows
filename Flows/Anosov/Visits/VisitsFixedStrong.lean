module

public import Flows.Anosov.Records.RecordsFixedPassage

/-! # Comparison at the transported height -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l x y z t : ℝ}

/-- Continuity of a strong arc.
Keep the stable label and the strong height fixed on a compact set. -/
theorem continuous_strong {b : Chart M} (R : Heights A b) {D : Set ℝ}
    (hd : IsCompact D) (hi : D ⊆ R.I) (hj : y ∈ R.J) (t : ℝ) :
    ContinuousOn (fun x => strong R ((x,y),t)) D := by
  have hn : (insert R.a D).Nonempty := ⟨_,mem_insert _ _⟩
  have hs : insert R.a D ⊆ R.I := insert_subset R.ha hi
  obtain ⟨a,ha,hm⟩ := (hd.insert R.a).exists_isMinOn hn continuousOn_id
  obtain ⟨c,hc,hM⟩ := (hd.insert R.a).exists_isMaxOn hn continuousOn_id
  have hI : insert R.a D ⊆ uIcc a c := fun _ hx => Icc_subset_uIcc ⟨hm hx,hM hx⟩
  have h := intervalIntegral.continuousOn_primitive_interval'
    (R.regular.horizontal a (hs ha) c (hs hc) y hj) (hI (mem_insert _ _))
  have hu : ContinuousOn (fun x => R.u x y) D :=
    continuousOn_const.sub (h.mono ((subset_insert _ _).trans hI))
  have hv : ContinuousOn (fun x => disk b (x,y)) D :=
    b.symm.continuousOn.comp ((continuousOn_id.prodMk continuousOn_const).prodMk
      continuousOn_const) (fun x hx => R.target _ ⟨hi hx,hj⟩)
  exact A.joint.comp_continuousOn (continuousOn_const.prodMk
    (A.joint.comp_continuousOn (hu.prodMk hv)))

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m m' : Measure (ℝ × ℝ)}
    {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ} {c C c' C' k : ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν'] [IsFiniteMeasure σ']

/-- Transport of normalized measures.
Use the actual elapsed time and the common terminal height. -/
theorem fixed_strong (Q : Band P n l) (R : Heights A Q.U.b)
    (R' : Heights A (Q.S.W n).b) (t : ℝ)
    (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d)
    (hi : Icc Q.a Q.b ⊆ R.I) (hj : Icc Q.c Q.d ⊆ R.J)
    (hi' : coord Q.S.f n '' Icc Q.a Q.b ⊆ R'.I)
    (hj' : coord Q.S.g n '' Icc Q.c Q.d ⊆ R'.J)
    (ho : OrdConnected Q.R.J)
    (hb : InBox μ Q.U.b m) (he : InBox μ (Q.S.W n).b m')
    (ht : MeasurePreserving (A.act n) μ μ)
    (h : Density m ν σ R.I R.J H c C) (h' : Density m' ν' σ' R'.I R'.J H' c' C')
    {D : Set ℝ} (hs : D ⊆ Icc Q.a Q.b) (hd : MeasurableSet D)
    (hp : 0 < ν.real D) (hw : 0 < σ.real (Icc Q.c Q.d))
    (hk : k ≤ (c'/C')*(c/C)) :
    let ξ := arcMeasure ν' (coord Q.S.f n '' D)
      (fun w => strong R' ((w,coord Q.S.g n y),arrival Q R R' x y t))
    let ζ := arcMeasure ν D (fun w => strong R ((w,y),t))
    ξ univ = 1 ∧ ∀ E, MeasurableSet E →
      k*ξ.real E ≤ ζ.real (A.act n ⁻¹' E) ∧ k*ζ.real (A.act n ⁻¹' E) ≤ ξ.real E := by
  have h₀ : OrdConnected Q.R.I := Q.first.symm ▸ ordConnected_Icc
  obtain ⟨hu,hv⟩ := P.regular Q.track
  have hc := (one_to_one hu h₀ le_rfl).1.mono Q.first.ge
  have hy' := hj' (mem_image_of_mem _ hy)
  have ha := continuous_strong R isCompact_Icc hi (hj hy) t
  have ha' := continuous_strong R' (isCompact_Icc.image_of_continuousOn hc) hi' hy'
    (arrival Q R R' x y t)
  exact Records.fixed_passage Q.track h₀ ho hu hv hb he ht h h' (hs.trans Q.first.ge)
    Q.second (hs.trans hi) hj hd measurableSet_Icc hp hw (ha.mono hs)
    ((image_mono hs).trans hi') hj' (ha'.mono (image_mono hs))
    (fun z hz => transport_strong Q R R' hx hy hi (hj hy) hi' hy' t z (hs hz)) hk

end Flows.Anosov.Visits
