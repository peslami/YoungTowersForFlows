module

public import Flows.Anosov.Passages.AnosovResidualProduct
public import Flows.Anosov.Passages.AnosovResidualTransfer
public import Flows.Anosov.Pressure.PlaqueEquilibrium
public import Flows.Anosov.Sections.MetricConclusionsStars
public import Flows.Anosov.Records.ScalesMarkedCover

/-! # Transverse measures of a transitive Anosov flow -/

@[expose] public section
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov
open Flows.Anosov.Flow Equilibrium Transverse Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {φ : M → ℝ} {s : Finset (Passage.Box A)}

/-- Transverse measures on an atlas.
The two intervals in each disk prescribe the normalization.
The transport estimate compares normalized measures on an arc
and its image, with either choice of endpoints at each end. -/
def AtlasProducts (μ : Measure M) (s : Finset (Passage.Box A)) :=
  ∃ η ∈ Ioc (0:ℝ) 1, ∀ I J : Passage.Box A → Set ℝ,
    (∀ U ∈ s, I U ⊆ labels U ∧ J U ⊆ labels U ∧ OrdConnected (I U) ∧
      OrdConnected (J U) ∧ (interior (I U)).Nonempty ∧ (interior (J U)).Nonempty) →
    ∃ B : ∀ U ∈ s, MeasuredBox μ U,
      (∀ U, ∀ hU : U ∈ s, TransverseProduct (B U hU) (I U) (J U) η) ∧
      ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧
        ∀ U (hU : U ∈ s) V (hV : V ∈ s) T S r r' p,
          A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
          A.hasArcLength r' (A.act T '' S) → A.act T '' S ⊆ V.outerBox → r' ≤ δ →
          let X := Visits.projection U '' S
          let X' := Visits.projection V '' (A.act T '' S)
          ∀ D D' : Set ℝ, interior X ⊆ D → D ⊆ X → interior X' ⊆ D' → D' ⊆ X' →
            let ξ := arcMeasure (B U hU).ν D (segmentMap U p)
            let ξ' := arcMeasure (B V hV).ν D' (segmentMap V (A.act T p))
            ∀ E, MeasurableSet E → k * ξ'.real E ≤ ξ.real (A.act T ⁻¹' E) ∧
              k * ξ.real (A.act T ⁻¹' E) ≤ ξ'.real E

variable [BorelSpace M]

/-- Uniformity over a finite atlas.
Choose the density exponent before the inner rectangles. The same
normalized marginals enter the power bounds and the arc estimates. -/
theorem atlas_products (hc : ∀ p, ∃ U ∈ s, p ∈ U.core)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hw : ∀ U ∈ s, ∃ (B : MeasuredBox μ U) (β : ℝ),
      0 < β ∧ Weight (labels U ×ˢ labels U) β B.H) :
    AtlasProducts μ s := by
  choose B β hβ hB using hw
  let f (i : s) := β i.val i.property
  obtain ⟨η,hη,hm⟩ := ((finite_range f).insert 1).isCompact.exists_isMinOn
    (insert_nonempty _ _) continuousOn_id
  have he : 0 < η := by
    rcases hη with rfl | ⟨i,rfl⟩
    · exact one_pos
    exact hβ _ _
  refine ⟨η,⟨he,hm (Or.inl rfl)⟩,?_⟩
  intro I J hIJ
  have hd (U) (hU : U ∈ s) :
      ∃ T : MeasuredBox μ U, TransverseProduct T (I U) (J U) η := by
    have hl : η ≤ β U hU := hm (Or.inr (mem_range_self (f := f) ⟨U,hU⟩))
    obtain ⟨hi,hj,hI,hJ,hx,hy⟩ := hIJ U hU
    obtain ⟨T,_,hT⟩ := transverse_product (B U hU) (weight_reduce (hB U hU) he.le hl)
      he hi hj hI hJ hx hy
    exact ⟨T,hT⟩
  choose T hT using hd
  exact ⟨T,hT,cover_assigned hc T hp⟩

/-- Lemma 11.7 (Transverse measures).
For any sufficiently fine finite atlas the density and both marginal
estimates hold in the original metric. The transport constants are
independent of the arc and the elapsed time. -/
theorem Flow.Transitive.transverse_measures (ht : A.Transitive) (he : A.Equilibrium φ μ) :
    ∃ ρ : Chart M → ℝ, (∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b) ∧
      ∀ s : Finset (Passage.Box A), (∀ p, ∃ U ∈ s, p ∈ U.core) →
        (∀ U ∈ s, 2*U.r < ρ U.b) → AtlasProducts μ s := by
  obtain ⟨G⟩ := A.adapted_metric
  have ha := (G.equilibrium_iff φ μ).mpr he
  obtain ⟨P,ν,σ,_,_,_,h,h₁,h₂⟩ := @three_plaques M G.space _ G.model φ G.a _ _ μ ht G.pos
    (fun t ht x => (G.multipliers t ht x).1)
    (fun t ht x => (G.multipliers t ht x).2) ha
  have H := G.local_products (@three_products M G.space _ _ G.model μ ν σ φ P ha h h₁ h₂).1
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨ρ,hρ,hw⟩ := H.weighted he.2.1.2
  exact ⟨ρ,hρ,fun s hc hs => atlas_products hc he.2.1.2 (fun U hU => hw U (hs U hU))⟩

/-- A measured atlas.
One can prescribe the center of a chart in the cover. -/
theorem Flow.Transitive.product_atlas (ht : A.Transitive) (he : A.Equilibrium φ μ) (p : M) :
    ∃ (P : Parameters A) (L : ℝ), 0 < L ∧ Scales.Marked P L p ∧ AtlasProducts μ P.s := by
  obtain ⟨ρ,hρ,h⟩ := ht.transverse_measures he
  obtain ⟨P,L,hL,hm,_,_,hs,_⟩ := Scales.marked_cover A p ρ hρ
  exact ⟨P,L,hL,hm,h _ P.cover hs⟩

end Flows.Anosov
