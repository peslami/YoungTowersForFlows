module

public import Flows.Anosov.Visits.VisitsArcNearby
public import Flows.Anosov.Visits.VisitsLabelContraction

/-! # Pullbacks from a terminal scale -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Flow Transverse Metric
variable {b : Chart M} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {G : ℝ × ℝ → ℝ}
    {c L r : ℝ} [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Expansion at a specified label.
Specify the initial intervals and terminal comparison for each small fixed scale. -/
def AtLabel (R : Heights A b) (ν : Measure ℝ) (F : M → ℝ) :=
  ∀ r : ℝ, 0 < r → ∃ (P : Measure M → Prop) (k : ℝ) (Q : ℕ → Set ℝ),
    PowerBound A F P ∧ 0 < k ∧ ∀ᶠ n in atTop,
      R.a ∈ Q n ∧ Q n ⊆ R.I ∧ MeasurableSet (Q n) ∧ ν (Q n) ≠ 0 ∧
      (∀ x ∈ Q n, ((x,R.d),R.u x R.d) ∈ b.target) ∧
      TerminalArc A (fun x => R.oU x R.d) (Q n) n r ∧
      ∃ ξ : Measure M, P ξ ∧ ξ univ = 1 ∧ ∀ E, MeasurableSet E →
        k*(arcMeasure ν (Q n) (fun x => R.oU x R.d)).real (A.act n ⁻¹' E) ≤ ξ.real E

/-- Pullbacks at the reference label.
Use contraction of labels, terminal bounds and stable thickening in every neighborhood. -/
theorem AtLabel.pullbacks (R : Heights A b) (h₀ : R.h = 0)
    (hb : InBox μ b m) (hd : Density m ν σ R.I R.J G a L)
    (hp : R.d ∈ (σ.restrict R.J).support) (hf : Continuous F) (ha : AtLabel R ν F) :
    ∃ c : ℝ, 0 < c ∧ Pullbacks A μ F (disk b (R.a,R.d)) c := by
  obtain ⟨D,c,hD,hc,hs⟩ := Plante.rates A
  refine ⟨c,hc,?_⟩
  intro C hC
  let r := C / D
  have hr : 0 < r := div_pos hC hD
  obtain ⟨P,k,Q,⟨ρ,hρ,hP⟩,hk,hQ⟩ := ha r hr
  obtain ⟨B,hB,hb'⟩ := hP ρ ⟨hρ,le_rfl⟩
  let γ := fun x => R.oU x R.d
  refine ⟨fun n => arcMeasure ν (Q n) γ,k⁻¹*B,ρ,by positivity,hρ,?_,?_⟩
  · filter_upwards [hQ] with n hn
    obtain ⟨hy,hi,hq,hm,_,ht,ξ,hξ,h₁,hu⟩ := hn
    have hg : AEMeasurable γ (ν.restrict (Q n)) := reference_measurable R hi hq
    have hμ := normalized_mass hm hg
    have : IsFiniteMeasure (arcMeasure ν (Q n) γ) := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure ξ := ⟨h₁.trans_lt ENNReal.one_lt_top⟩
    refine ⟨hμ,?_,terminal A hf hk hu (hb' ξ hξ)⟩
    have hx : disk b (R.a,R.d) ∈ γ '' Q n := ⟨R.a,hy,disk_reference R h₀⟩
    have h := ht.almost hr.le (fun s h => (hs s h).2) hq hg hx
    have he : D*r = C := mul_div_cancel₀ _ hD.ne'
    rw [he] at h
    filter_upwards [h] with y hy'
    intro s h'
    rw [dist_comm]
    exact hy' s h'
  intro U ho hu t ht
  obtain ⟨ε,he,hε⟩ := neighborhood_near R h₀ hb hd hp (ho.mem_nhds hu) ht hD
    (fun s h => (hs s h).1)
  have hl := labels_near (Q := Q) R h₀ hc hr.le (fun s h => (hs s h).2)
    (hQ.mono fun _ h => ⟨h.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩) he
  filter_upwards [hQ,hl] with n hn hl'
  exact hε _ hn.2.1 hn.2.2.1 hn.2.2.2.1 hl'

end Flows.Anosov.Visits
