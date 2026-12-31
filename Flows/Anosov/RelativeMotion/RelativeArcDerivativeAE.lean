module

public import Flows.Anosov.RelativeMotion.RelativeFiniteSeries

/-! # Derivatives along one reference arc -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {R : TestArc P} {δ x G l : ℝ} {T : Chain A}

/-- Admissible label.
Record a stopped chain, derivative data and summability at the given label. -/
structure TestArc.AtLabel (R : TestArc P) (h : Reference A V) (x G l : ℝ) (T : Chain A) : Prop where
  inside : x ∈ R.I
  summable : Summable (fun i : ℕ => P.q^i * h.jac i (R.point x))
  data : ChainData P R.U T x R.y (Icc R.a R.b) (R.W x) (fun i => h.jac i (R.point x)) G l

/-- Existence of admissible labels.
Use uniform constants on a fixed range of time shifts. -/
theorem Parameters.labels_ae (P : Parameters A) (h : Reference A V) (B : ℝ) :
    ∃ σ G l : ℝ, 0 < σ ∧ 0 < G ∧ 0 < l ∧ ∀ R : TestArc P, |R.s| ≤ B →
      Icc R.a R.b ⊆ ball R.y σ →
      ∀ᵐ x ∂volume.restrict R.I, ∃ T, R.AtLabel h x G l T := by
  obtain ⟨σ,l,hσ,hl,hs⟩ := P.stopped
  obtain ⟨G,hG,hg⟩ := P.at_reference h (B+2)
  refine ⟨σ,G,l,hσ,hG,hl,?_⟩
  intro R hB hr
  obtain ⟨_,_,hf⟩ := P.arc_series h R.U B P.positive.le P.decay R.chart
  filter_upwards [ae_restrict_mem R.first.measurableSet,(hf R rfl hB).2] with x hx hsum
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  obtain ⟨T,hT⟩ := hs R.U R.chart x (R.inner hx) R.y (R.full hy)
  have hw := R.profile.weight ordConnected_Icc hx
  refine ⟨T,hx,hsum,hT _ R.full hy hr,hy,isCompact_Icc,hw.continuous,?_⟩
  intro n S
  rw [R.point_eq]
  exact hg R.U R.I _ R.y R.W R.profile hy x hx _
    ((abs_add_le _ _).trans (add_le_add hB
      (arc_height (U := R.U) (R.inner hx) (R.full hy)).le)) n S (T.cut n)

/-- Projected derivative.
Apply the expansion along the stopped chain. -/
theorem TestArc.AtLabel.derivative {h : Reference A V} (hx : R.AtLabel h x G l T) :
    PowerLimit (Icc R.a R.b) P.α
      (fun v z t => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
      (project (R.W x) R.a R.b (T.linearPart R.U (R.W x) x R.y)) := by
  have hw := R.profile.weight ordConnected_Icc hx.inside
  exact PowerLimit.projected (F := fun v => (A.coefficients R.U.b).time x (x+v))
    (c := fun v => vertical R.U (x+v) R.y - vertical R.U x R.y)
    (hx.data.expansion hx.summable R.chart (R.inner hx.inside)
      (R.full.trans (inner_labels R.U)) hw)
    hw R.length P.interval (P.smaller.trans P.unit).le

/-- Positive discount without a witness.
Deduce vanishing at almost every label. -/
theorem Parameters.vanish_positive (P : Parameters A) (h : Reference A V) (B : ℝ)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => log (h.jac t x)) 0)
    (hc : Continuous (divergence h)) (hδ : 0 < δ) :
    ∃ σ G l : ℝ, 0 < σ ∧ 0 < G ∧ 0 < l ∧ ∀ R : TestArc P, |R.s| ≤ B →
      Icc R.a R.b ⊆ ball R.y σ → (∀ x, ¬ R.ForwardWitness h δ x) →
      ∀ᵐ x ∂volume.restrict R.I, ∃ T : Chain A, R.AtLabel h x G l T ∧
        ¬ R.detected x (T.linearPart R.U (R.W x) x R.y) := by
  obtain ⟨σ,G,l,hσ,hG,hl,ha⟩ := P.labels_ae h B
  refine ⟨σ,G,l,hσ,hG,hl,?_⟩
  intro R hs hr hw
  filter_upwards [ha R hs hr,R.finite_ae h hd hc hδ] with x hx hf
  obtain ⟨T,hT⟩ := hx
  exact ⟨T,hT,fun ht => hw x ((R.witness_iff h hT.inside hf hT.derivative).mpr ht)⟩

end Flows.Anosov.Relative
