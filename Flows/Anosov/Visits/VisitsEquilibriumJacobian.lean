module

public import Flows.Anosov.Visits.VisitsEquilibriumAtlas
public import Flows.Anosov.Visits.VisitsArcPieces
public import Flows.Anosov.Visits.PassageReference

/-! # Jacobian estimates for the equilibrium measure and unstable arcs -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov
open Flows.Anosov.Flow Relative Transverse Visits
open Passage (Reference Volume chartDensity)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ : Measure M} {φ : M → ℝ}

/-- Signed Jacobian and future integral estimates.
The sign restriction depends on the mean for the equilibrium measure,
even when the estimate is taken on a single arc. -/
def Visits.JacobianEstimates {V : Volume M} (v : Reference A V)
    (μ : Measure M) (δ ρ C c : ℝ) (ξ : Measure M) :=
  let F := signed (divergence v) δ true
  (∀ a : Bool, a = true ∨ (∫ x, divergence v x ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
    (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (if a then v.jac t x else (v.jac t x)⁻¹))^ρ)
      ∂ξ) ≤ ENNReal.ofReal (C * exp (-c*t))) ∧
  (∫⁻ x, (improper A F x)^ρ ∂ξ) ≤ ENNReal.ofReal C ∧
  ∀ᵐ x ∂ξ, improper A F x < ∞

/-- Lemma 12.2 (Jacobian estimates on strong unstable arcs).
Choose a measured atlas before the reference volume and length range.
A single exponent and bound work for the equilibrium measure, for the
normalized arc measures and for the terminal integral on the initial
interval. The inverse Jacobian is included when the mean vanishes. -/
theorem Flow.Transitive.arc_jacobian (ht : A.Transitive) (he : A.Equilibrium φ μ) (p₀ : M) :
    ∃ (P : Parameters A) (B : ∀ U ∈ P.s, MeasuredBox μ U) (R η : ℝ),
      0 < R ∧ Scales.Marked P R p₀ ∧ η ∈ Ioc (0:ℝ) 1 ∧
      (∀ U, ∀ hU : U ∈ P.s, TransverseProduct (B U hU) (labels U) (labels U) η) ∧
      ∀ {V : Volume M} (v : Reference A V),
      (∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) →
      ∀ δ : ℝ, Regime (∫ x, divergence v x ∂μ) δ →
      ∀ l L : ℝ, 0 < l → 0 < L →
      let F := signed (divergence v) δ true
      ∃ ρ C c : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧ 0 < c ∧
        (∀ ξ, GeometricArcs B l ξ →
          JacobianEstimates v μ δ ρ C c ξ) ∧
        (∀ S r, A.hasArcLength r S → l ≤ r →
          ∃ n : ℕ, 0 < n ∧ ∃ (W : Fin n → Set M) (ν : Fin n → Measure M),
            S = ⋃ i, W i ∧
            (∀ i, A.hasArcLength (r/n) (W i) ∧ ν i (W i) = 1 ∧ ν i univ = 1 ∧
              ∃ U, ∃ hU : U ∈ P.s, W i ⊆ U.outerBox ∧
                ∃ p ∈ W i, ν i = segmentMeasure U (B U hU).ν (W i) p) ∧
            ∀ w : Fin n → ℝ≥0∞, ∑ i, w i = 1 →
              JacobianEstimates v μ δ ρ C c (Measure.sum (fun i => w i • ν i))) ∧
        ∀ U (hU : U ∈ P.s) T S r r' p,
          A.hasArcLength r S → S ⊆ U.outerBox → p ∈ S →
          A.hasArcLength r' (A.act T '' S) → r' ∈ Icc l L →
          let I := projection U '' S
          let ν := (B U hU).ν
          ∀ Q : Set ℝ, interior I ⊆ Q → Q ⊆ I → MeasurableSet Q →
          let νI := (ν Q)⁻¹ • ν.restrict Q
          νI Q = 1 ∧
            (∫⁻ u, (improper A F (A.act T (segmentMap U p u)))^ρ ∂νI) ≤ ENNReal.ofReal C := by
  obtain ⟨P,B,R,η,hR,hp,hη,hB⟩ := ht.visit_atlas he p₀
  refine ⟨P,B,R,η,hR,hp,hη,hB,?_⟩
  intro V v hv δ hm l L hl hL F
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨m,hm',hsplit⟩ := arc_pieces B hl
  obtain ⟨ρ,D,c,E,H,hρ,hD,hc,_,_,hg,hw⟩ :=
    range_jacobian B he.2.1.2 (ht.support he).2 he.2.1.1 v hv hm L hL m hm'.1
  have aux (ξ) (hξ : GeometricArcs B m ξ) : JacobianEstimates v μ δ ρ (max D (max E H)) c ξ := by
    obtain ⟨hd,hi,hf⟩ := hg ξ hξ
    refine ⟨fun a ha t ht' => (hd a ha t ht').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)),?_,hf⟩
    exact hi.trans (ENNReal.ofReal_le_ofReal ((le_max_left E H).trans (le_max_right _ _)))
  refine ⟨ρ,max D (max E H),c,hρ,lt_max_of_lt_left hD,hc,?_,?_,?_⟩
  · intro ξ hξ
    apply aux
    rcases hξ with heq | ⟨U,hU,W,hW,r,hr,hS,p,hp',hx⟩
    · exact Or.inl heq
    exact Or.inr ⟨U,hU,W,hW,r,hm'.2.trans hr,hS,p,hp',hx⟩
  · intro S r ha hr
    obtain ⟨n,hn,W,ν,hw',_,hi,hw''⟩ := hsplit S r ha hr
    refine ⟨n,hn,W,ν,hw',?_,fun w h => (hw'' w h).jacobian aux⟩
    intro i
    obtain ⟨hi₁,hi₂,hi₃,_,hi₄⟩ := hi i
    exact ⟨hi₁,hi₂,hi₃,hi₄⟩
  intro U hU T S r r' p h₁ h₂ h₃ h₄ h₅ I ν Q hi hs hQ νI
  obtain ⟨hn,hb⟩ := hw U hU T S r r' p h₁ h₂ h₃ h₄ ⟨hm'.2.trans h₅.1,h₅.2⟩ Q hi hs hQ
  exact ⟨hn,hb.trans (ENNReal.ofReal_le_ofReal ((le_max_right E H).trans (le_max_right _ _)))⟩

end Flows.Anosov
