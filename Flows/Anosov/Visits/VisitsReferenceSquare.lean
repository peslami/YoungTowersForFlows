module

public import Flows.Anosov.Visits.VisitsLongSquare

/-! # Uniform estimate on reference intervals -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}




/-- All reference intervals.
Combine short and long intervals under the same cutoff. -/
theorem Cutoff.reference_square (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := (B U hU).ν
    let w := fun ε u => weight A (visits A F χ φ) a ε (γ u)
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧
      (∫⁻ u in closedBall (0:ℝ) U.r, w (2*ε₀) u ∂ν) < ∞ ∧
      ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ x b : ℝ, x < b → Icc x b ⊆ ball (0:ℝ) U.r →
      ∀ D : Set ℝ, Ioo x b ⊆ D → D ⊆ Icc x b → MeasurableSet D →
        (∫⁻ u, w ε u ^ 2 ∂((ν D)⁻¹ • ν.restrict D)) ≤
          (⨅ u : D, w ε u ^ 2) * ENNReal.ofReal L := by
  intro γ ν w
  let := (B U hU).first
  obtain ⟨r,ε₁,L,hr,he₁,hL,hg⟩ := h.reference_short hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t
  obtain ⟨δ,hδ,hb⟩ := h.box_estimates hχ (B U hU) hp he hμ (covered_product B) hη hF hh hn ha hm
  have hv := h.visit hχ A (hF.continuous hη)
  obtain ⟨ρ,hρ,hw⟩ := hv.full_reference (ν := ν) (a := a) hδ
    (fun l hl => (hb l hl).2) (inner_labels U hy) t
  have hi : IsCompact (labels U) := isCompact_closedBall _ _
  have hi' : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨k,hk,hk'⟩ := terminal_mass (B U hU).horizontal hi (outer_origin U).first hi' hr
  obtain ⟨D,hD,hd⟩ := long_square hk hw
  let ε₀ := min ε₁ (ρ/2)
  have h2 : 2*ε₀ ≤ ρ := by linarith [show ε₀ ≤ ρ/2 from min_le_right _ _]
  refine ⟨ε₀,max L D,lt_min he₁ (by positivity),lt_max_of_lt_left hL,?_,?_⟩
  · apply lt_of_le_of_lt _ hw
    apply lintegral_mono
    intro u
    simpa only [pow_one] using weight_power A (visits A F χ φ) a (n := 1) (ε := 2*ε₀)
      (ρ := ρ) (by simpa using h2) (γ u)
  intro ε hε x b hxb hiX Q hQ hQ' hM
  rcases lt_or_ge (b-x) r with hs|hs
  · exact (hg ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ x b hxb hs hiX Q hQ hQ' hM).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hsub := hQ'.trans hiX
  exact (hd ε hε.1.le (by linarith [hε.2]) Q (hsub.trans ball_subset_closedBall)
    (hk' Q (hsub.trans (inner_labels U)) x b hQ hs)).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end Flows.Anosov.Visits
