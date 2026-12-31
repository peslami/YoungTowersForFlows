module

public import Flows.Anosov.Visits.VisitsAtlasPowers
public import Flows.Anosov.RelativeMotion.RelativeStableIntegral

/-! # Transferring normalized measures to the atlas -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {x y l k δ t : ℝ} {n : ℕ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Positive mass on assigned labels.
Use the interior interval without requiring endpoints. -/
theorem assigned_positive {a b : ℝ} {D : Set ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : IntervalBounds ν (labels U)) (hab : a < b) (hi : Icc a b ⊆ ball (0:ℝ) U.r)
    (hd : Ioo a b ⊆ D) : 0 < ν.real D := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h
  have he : (interior (Ioo a b)).Nonempty := by
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr hab
  have hp := (g _ _ ordConnected_Ioo ordConnected_Icc Ioo_subset_Icc_self
    (hi.trans (inner_labels U)) he).1
  exact hp.trans_le (measureReal_mono hd)

/-- Normalized passage comparison.
Select a common constant over the initial and terminal boxes. -/
theorem atlas_transfer (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hk : ∀ U, ∀ hU : U ∈ P.s, ∀ W, ∀ hW : W ∈ P.s,
      k ≤ ((B W hW).c/(B W hW).C)*((B U hU).c/(B U hU).C))
    (Q : Band P n l) (R : Heights A Q.U.b)
    (hI : R.I = labels Q.U) (hJ : R.J = labels Q.U) (ho : OrdConnected Q.R.J)
    (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) (ht : t + R.u x y = 0)
    {D : Set ℝ} (h₁ : Ioo Q.a Q.b ⊆ D) (h₂ : D ⊆ Icc Q.a Q.b) (hm : MeasurableSet D)
    (hw : ∀ u ∈ Icc Q.a Q.b, dist (coord Q.S.f n u) (coord Q.S.f n x) < δ) :
    let ν := (B Q.U Q.member).ν
    let ζ := arcMeasure ν D (fun u => strong R ((u,y),t))
    ν D ≠ 0 ∧ ∃ ξ, AtlasFamily B δ l ξ ∧ ξ univ = 1 ∧ ∀ E, MeasurableSet E →
      k*ξ.real E ≤ ζ.real (A.act n ⁻¹' E) ∧ k*ζ.real (A.act n ⁻¹' E) ≤ ξ.real E := by
  let W := Q.S.W n
  have hW : W ∈ P.s := Q.track.2.1 n le_rfl
  let G := B Q.U Q.member
  let H := B W hW
  let := G.first
  let := G.second
  let := H.first
  let := H.second
  have hi : Icc Q.a Q.b ⊆ R.I := hI.symm ▸ Q.inner.trans (inner_labels Q.U)
  have hj : Icc Q.c Q.d ⊆ R.J := hJ.symm ▸ Q.stable.trans (inner_labels Q.U)
  have hf : coord Q.S.f n '' Icc Q.a Q.b ⊆ labels W := by
    rintro _ ⟨u,hu,rfl⟩
    exact (full_coord Q.track le_rfl (Q.first.ge hu) (Q.second hy)).1
  have hg : coord Q.S.g n '' Icc Q.c Q.d ⊆ labels W := by
    rintro _ ⟨v,hv,rfl⟩
    exact (full_coord Q.track le_rfl (Q.first.ge hx) (Q.second hv)).2
  have hd : Density G.m G.ν G.σ R.I R.J G.H G.c G.C := by
    rw [hI,hJ]
    exact G.density
  have ha := assigned_positive G.horizontal Q.hor Q.inner h₁
  have hb := assigned_positive G.vertical Q.ver Q.stable Ioo_subset_Icc_self
  have h := fixed_strong Q R (outer_origin W) t hx hy hi hj hf hg ho G.inside H.inside
    (hp n) hd H.density h₂ hm ha hb (hk _ Q.member _ hW)
  refine ⟨fun hz => ha.ne' ?_,_,⟨W,hW,in_terminal Q R (outer_origin W) H.ν
    rfl hx hy ht h₁ h₂ hm hw⟩,h⟩
  change G.ν D = 0 at hz
  simp [Measure.real,hz]

end Flows.Anosov.Visits
