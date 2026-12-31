module

public import Flows.Anosov.Passages.TransverseTransport

/-! # Normalized measures on parametrized arcs -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {I J Q R I' J' Q' R' : Set ℝ} {m m' : Measure (ℝ × ℝ)}
    {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ} {c C c' C' : ℝ}
    {γ γ' : ℝ → M} {E : Set M}

/-- Arc measure.
Push the restricted first marginal to the arc and divide by the mass of the parameter interval. -/
def arcMeasure (ν : Measure ℝ) (Q : Set ℝ) (γ : ℝ → M) :=
  (ν Q)⁻¹ • (ν.restrict Q).map γ

/-- Reading on a Borel set.
Express the arc measure by the preimage in the parameter interval. -/
theorem arc_read (ν : Measure ℝ) (hQ : MeasurableSet Q) (hg : ContinuousOn γ Q)
    (hE : MeasurableSet E) :
    MeasurableSet (γ ⁻¹' E ∩ Q) ∧
    (arcMeasure ν Q γ).real E = ν.real (γ ⁻¹' E ∩ Q) / ν.real Q := by
  classical
  constructor
  · have hm : Measurable (Q.piecewise γ (fun _ => γ 0)) :=
      hg.measurable_piecewise continuousOn_const hQ
    have hh : γ ⁻¹' E ∩ Q = (Q.piecewise γ (fun _ => γ 0)) ⁻¹' E ∩ Q := by
      ext x
      by_cases hx : x ∈ Q <;> simp [hx]
    rw [hh]
    exact (hE.preimage hm).inter hQ
  rw [Measure.real,arcMeasure,smul_apply,Measure.map_apply_of_aemeasurable
    (hg.aemeasurable hQ) hE,Measure.restrict_apply' hQ,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

/-- Mass of an arc.
Apply the preimage identity to the entire space. -/
theorem arc_mass [IsFiniteMeasure ν] (hQ : MeasurableSet Q) (hg : ContinuousOn γ Q)
    (hp : 0 < ν.real Q) : (arcMeasure ν Q γ).real univ = 1 := by
  rw [(arc_read ν hQ hg MeasurableSet.univ).2,preimage_univ,univ_inter,div_self hp.ne']

omit [MetricSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Image of a parameter subset.
Use the map onto the terminal interval to identify both sets of labels. -/
theorem arc_image {T : M → M} {X : ℝ → ℝ} (hx : X '' Q = Q')
    (hf : ∀ x ∈ Q, T (γ x) = γ' (X x)) (E : Set M) :
    X '' (γ ⁻¹' (T ⁻¹' E) ∩ Q) = γ' ⁻¹' E ∩ Q' := by
  rw [← hx]
  ext y
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨show γ' (X x) ∈ E by rw [← hf x hb]; exact ha,⟨x,hb,rfl⟩⟩
  rintro ⟨ha,x,hb,rfl⟩
  exact ⟨x,⟨show T (γ x) ∈ E by rw [hf x hb]; exact ha,hb⟩,rfl⟩

/-- Comparison of arc measures.
Apply transverse transport to the Borel preimages and their full intervals. -/
theorem arc_comparison [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν']
    [IsFiniteMeasure σ'] (h : Density m ν σ I J H c C) (h' : Density m' ν' σ' I' J' H' c' C')
    (hq : Q ⊆ I) (hr : R ⊆ J) (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hs : 0 < σ.real R) (hg : ContinuousOn γ Q)
    (hq' : Q' ⊆ I') (hr' : R' ⊆ J') (hQ' : MeasurableSet Q') (hR' : MeasurableSet R')
    (hp' : 0 < ν'.real Q') (hs' : 0 < σ'.real R') (hg' : ContinuousOn γ' Q')
    {T : M → M} {X : ℝ → ℝ} (ht : Measurable T) (hx : X '' Q = Q')
    (hf : ∀ x ∈ Q, T (γ x) = γ' (X x))
    (hm : ∀ D ⊆ Q, MeasurableSet D → m.real (D ×ˢ R) = m'.real ((X '' D) ×ˢ R'))
    (hE : MeasurableSet E) :
    (c/C)*(c'/C')*(arcMeasure ν' Q' γ').real E ≤ (arcMeasure ν Q γ).real (T ⁻¹' E) ∧
    (c'/C')*(c/C)*(arcMeasure ν Q γ).real (T ⁻¹' E) ≤ (arcMeasure ν' Q' γ').real E := by
  obtain ⟨ha,he⟩ := arc_read ν hQ hg (hE.preimage ht)
  obtain ⟨ha',he'⟩ := arc_read ν' hQ' hg' hE
  rw [he,he']
  apply h.transport h' (inter_subset_right.trans hq) hq hr ha hQ hR hp hs
    (inter_subset_right.trans hq') hq' hr' ha' hQ' hR' hp' hs'
  · rw [hm _ inter_subset_right ha,arc_image hx hf E]
  rw [hm _ Subset.rfl hQ,hx]

end Flows.Anosov.Transverse
