module

public import Flows.Anosov.Arcs.ArcCorrelation
public import Flows.Anosov.Arcs.ArcAtlas

/-! # Equidistribution on a strong unstable arc -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {P : BorelFlow M}
variable [ChartedSpace Space M] {A : Flow M}

/-- Weighted equidistribution on an unstable arc.
The fixed stable label and the height radius may vary after the
constants and the exponential rate have been chosen. -/
theorem full_arc (hp : P.act = A.act) {μ : Measure M} (hμ : μ univ = 1)
    (hm : ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CorrelationRate P μ ℝ a b C c)
    (b : Box P) (hb : ProductFormula b μ)
    (hplace : ContinuousOn (place b) (parameters b)) (ho : OpenBox b) :
    Weighted P μ b.toFamily := by
  intro γ α hγ hα
  obtain ⟨β,d,C,hβ,hd,_,hW⟩ := observable b hplace ho hγ
  obtain ⟨a,p,ha,hp',hm'⟩ := hm β α hβ.1 hβ.2 hα.1 hα.2
  obtain ⟨L,K,c,hL,hK,hc,hh⟩ := comparison b hp
  let r := min 1 (b.h/4)
  have hr : 0 < r := lt_min one_pos (div_pos b.height (by norm_num))
  refine ⟨a*d/r^2 + (L*r)^α + K^α,min (p/3*α) (c*α),by positivity,
    lt_min (mul_pos (by positivity) hα.1) (mul_pos hc hα.1),?_⟩
  intro v hv g G hg t ht f hs F hf
  let δ := r * exp (-(p/3)*t)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ r :=
    mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hp']) ht))
  obtain ⟨w,k,hw,hw'⟩ := hW v hv δ hδ (hu.trans (min_le_left _ _)) (hu.trans (min_le_right _ _))
  have htest := hw' f hs F hf
  have he := hw.correlation hplace hb hμ hv hf hβ htest hα hg (hh v hv α hα g G hg t ht δ)
  have hmix := hm' _ _ _ _ htest hg t ht
  rw [Real.norm_eq_abs] at hmix
  refine he.trans ((add_le_add hmix le_rfl).trans ?_)
  exact height_rate ha hp' hd hr hL hK hα hf.nonneg hg.nonneg ht

end Flows.Anosov.Arcs
