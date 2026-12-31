module

public import Flows.Anosov.Scales.VisitsMeasuredOneEnd
public import Flows.Anosov.Scales.ScalesProjectedOneEnd

/-! # Displacements from a forward witness at zero discount -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Relative Passage Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Cutoff case.
Specify the order of choice for the weight threshold and the visit function. -/
def CutoffFirst (P : Parameters A) (μ : Measure M) (h : Reference A V) :=
  ∀ B : ∀ U ∈ P.s, MeasuredBox μ U,
    ∀ U, ∀ hU : U ∈ P.s, ∀ x z p q c d : ℝ, x < z → p < q → c < d →
      Icc x z ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc p q ⊆ Icc c d → ∀ y ∈ Icc c d, ∀ t : ℝ,
      let F := Visits.signed (divergence h) 0 true
      let X := fun w => (U.b w).1.1
      let γ := fun u => strong (outer_origin U) ((u,y),t)
      let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
      let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ D ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
        tsupport χ ⊆ U.core →
        let Z := X '' (tsupport χ ∩ {w | improper A F w ≤ ENNReal.ofReal D})
        IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
          OneEnd U (Icc x z) Z c d p q P.α ∧
          (Z ⊆ interior (Icc x z) → ∀ a > 0, a < (∫ w, visits A F χ φ w ∂μ)/3 →
          Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a ε γ))

/-- Fixed first point on the projected sublevel.
Use the uniform bound on the improper integral. -/
theorem fixed_sublevel_displacements (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hf : Carries P h 0)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : (∫ p, divergence h p ∂μ) < 0) :
    CutoffFirst P μ h := by
  have H := projected_one_end P h hd hf
  obtain ⟨_,_,hH⟩ := divergence_holder h hd
  have hh := signed_holder hH 0 true
  have hneg : (∫ p, Visits.signed (divergence h) 0 true p ∂μ) < 0 := by
    simpa [Visits.signed] using hn
  intro B U hU x z p q c d hx hpq hcd hi hj hJ y hy t F X γ ν σ K φ hφ h₀
  have hz : φ 0 = 0 := h₀.self_of_nhdsWithin (by simp)
  obtain ⟨C₀,_,hc,_,hg⟩ := H U hU _ hi c d p q hcd hpq hj hJ y hy t φ h₀
  refine ⟨C₀,hc,?_⟩
  rintro D hD χ hχ ⟨G,hG⟩ hs Z
  obtain ⟨hZ,_,hv,_,ho⟩ := hg D hD χ hs
  refine ⟨hZ,hv,ho,?_⟩
  intro hsub a ha hm
  exact hφ.fixed_one_end hχ B hp he hμ zero_lt_one hh hG hneg ha hm
    (.inl hz) hU (hj hy) t hx hpq hi hj hJ hZ hsub P.interval (P.smaller.trans P.unit).le ho

/-- Displacements on the sublevel.
Use the fixed first label and unit multiplier. -/
theorem sublevel_displacements (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hf : Carries P h 0)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : (∫ p, divergence h p ∂μ) < 0) :
    ∃ l > 0, ∀ U, ∀ hU : U ∈ P.s, ∀ x z p q c d : ℝ, x < z → p < q → c < d →
      Icc x z ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc p q ⊆ Icc c d → d-c < l → ∀ y ∈ Icc c d, ∀ t : ℝ,
      let F := Visits.signed (divergence h) 0 true
      let X := fun w => (U.b w).1.1
      let γ := fun u => strong (outer_origin U) ((u,y),t)
      let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
      let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ D ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
        tsupport χ ⊆ U.core →
        let Z := X '' (tsupport χ ∩ {w | improper A F w ≤ ENNReal.ofReal D})
        IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
          (Z ⊆ interior (Icc x z) → ∀ a > 0, a < (∫ w, visits A F χ φ w ∂μ)/3 →
          Displacements (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a ε γ)) := by
  have g := fixed_sublevel_displacements h hd hf hp he hμ hn
  refine ⟨1,one_pos,?_⟩
  intro U hU x z p q c d hx hpq hcd hi hj hJ _ y hy t F X γ ν σ K φ hφ h₀
  obtain ⟨C₀,hc,H⟩ := g B U hU x z p q c d hx hpq hcd hi hj hJ y hy t K φ hφ h₀
  refine ⟨C₀,hc,?_⟩
  intro D hD χ hχ hG hs
  obtain ⟨hz,hv,_,ho⟩ := H D hD χ hχ hG hs
  exact ⟨hz,hv,fun hZ a ha hm => (ho hZ a ha hm).displacements⟩

end Flows.Anosov.Scales
