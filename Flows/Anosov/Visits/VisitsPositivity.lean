module

public import Flows.Anosov.Visits.VisitsNeighborhood

/-! # Strict positivity for the cutoff visit -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ν η : ℝ}
    {x : M} {φ : ℝ → ℝ} {K : ℝ≥0} {χ : M → ℝ}

/-- Arcs obtained by pullback.
Return a family of normalized arc measures and shrinking neighborhoods at the chosen scale. -/
def Pullbacks (A : Flow M) (μ : Measure M) (F : M → ℝ) (x : M) (ν : ℝ) :=
  ∀ C : ℝ, 0 < C → ∃ (σ : ℕ → Measure M) (L ρ : ℝ), 0 ≤ L ∧ 0 < ρ ∧
    (∀ᶠ n in atTop, σ n univ = 1 ∧
      (∀ᵐ y ∂σ n, ∀ s ∈ Icc (0:ℝ) n,
        dist (A.act s y) (A.act s x) ≤ C*exp (-ν*(n-s))) ∧
      (∫⁻ y, (improper A F (A.act n y))^ρ ∂σ n) ≤ ENNReal.ofReal L) ∧
    ∀ U : Set M, IsOpen U → x ∈ U → ∀ r : ℝ, 0 < r →
      ∀ᶠ n in atTop, Nonempty (ArcNeighborhood A μ (σ n) U r ν)

/-- Positive plateau measure.
Keep the plateau fixed and vary the supporting neighborhood. -/
theorem Cutoff.positive_set (h : Cutoff K φ) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hν : 0 < ν) (hx : improper A F x ≠ ∞) (hp : ∀ᶠ u in 𝓝 (reciprocal A F x), φ u = 1)
    (ha : Pullbacks A μ F x ν) {U : Set M} (hu : IsOpen U) (hU : x ∈ U) :
    0 < μ {y | y ∈ U ∧ φ (reciprocal A F y) = 1} := by
  obtain ⟨D,hD,hp'⟩ := h.threshold (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hx hp
  obtain ⟨d,hd,hd'⟩ := exists_between hD
  obtain ⟨C,hC,hc⟩ := positive_arc hF he hν hx hd
  obtain ⟨σ,L,ρ,hL,hρ,hs,hg⟩ := ha C hC
  let f (r : ℝ) := exp (2*B*r + B*r^η*(ν*η)⁻¹) * d
  have hf : Continuous f := by unfold f; fun_prop (disch := positivity)
  have h₀ : f 0 < D := by simpa [f,Real.zero_rpow he.ne'] using hd'
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((hf.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀))).exists
  obtain ⟨n,hn,⟨N⟩⟩ := ((hc σ L ρ hL hρ hs).and (hg U hu hU r hr)).exists
  refine (N.transfer hF he hr.le hν hu.measurableSet ((ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/2)).trans_le hn)).trans_le (measure_mono ?_)
  rintro y ⟨hy,hy'⟩
  refine ⟨hy,hp' y (hy'.trans ?_)⟩
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hr'.le

/-- Positive integral of the modified visits.
Allow the support of the ordinary visit to shrink around the selected point. -/
theorem Cutoff.positive [IsFiniteMeasure μ] (h : Cutoff K φ) (hF : Framework.HolderControl F η B)
    (he : 0 < η) (hν : 0 < ν) (hx : improper A F x ≠ ∞)
    (hp : ∀ᶠ u in 𝓝 (reciprocal A F x), φ u = 1)
    (ha : Pullbacks A μ F x ν) (hχ : Visit χ) (hv : ∀ᶠ p in 𝓝 x, 0 < χ p) :
    0 < ∫ y, visits A F χ φ y ∂μ := by
  obtain ⟨U,hs,hu,hU⟩ := mem_nhds_iff.mp (show {y | 0 < χ y} ∈ 𝓝 x from hv)
  apply (h.visit hχ A (hF.continuous he)).positive
  refine (h.positive_set hF he hν hx hp ha hu hU).trans_le (measure_mono ?_)
  rintro y ⟨hy,hy'⟩
  change 0 < visits A F χ φ y
  rw [visits,hy',mul_one]
  exact hs hy

end Flows.Anosov.Visits
