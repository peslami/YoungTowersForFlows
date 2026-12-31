module

public import Flows.Framework.Displacement.OneBoxBand
public import Flows.Framework.Criteria.YoungBox

/-! # The displacement conditions for a single box -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}

variable {D : Data X Y}

omit [MeasurableSpace X] in
/-- Continuation in one box. With no restriction
on the replacement past, coherence gives the strip estimate
along every finite sequence of inverse branches. -/
theorem Follows.full {x z : X} (h : Follows B m D C b β r x z)
    (hu : (univ,univ) ∈ D.boxes) :
    AlongPair B D.gauge m b (C * r ^ (1 + 2*β)) x z := by
  intro w i
  exact ((h w).change i _ hu (mem_univ _) (mem_univ _)).mono fun _ hy =>
    (hy (mem_univ _)).mono fun _ hv => hv (mem_univ _)

/-- Full-box converse hypotheses. For the
displayed gauge bound, each admissible anchor controls all second
pasts. The replacement in coherence only needs almost every past. -/
theorem full_bands (hm : m univ = 1)
    (h : SmallDyadic fun r => ∃ D, Band B ν m Z W C c γ b β α r D ∧
      (univ,univ) ∈ D.boxes ∧
      ∀ x z, ∀ᵐ y ∂m, ∀ v, magnitude B.shift x z y v ≤ ENNReal.ofReal C * D.gauge x z y) :
    FullBoxBands B ν m Z W β b C c γ := by
  obtain ⟨δ,hδ,hs⟩ := h
  refine ⟨δ,hδ,fun r hr hrδ hd => ?_⟩
  obtain ⟨D,hD,hu,ha⟩ := hs r hr hrδ hd
  refine ⟨D.gauge,ha,fun ρ hρ hb => ?_⟩
  obtain ⟨σ,hw⟩ := hD.triples ρ hρ hb _ hu
  refine ⟨σ,?_,?_,?_⟩
  · simpa only [past_univ hm,inter_univ] using hw.estimates
  · simpa only [inter_univ,Measure.restrict_univ,GaugeSizeAE] using hw.size
  · have he := hw.follows
    simp only [inter_univ] at he
    exact he.mono fun _ hz => hz.mono fun _ ht => ⟨ht.1.full hu,ht.2.full hu⟩

end Boxes

/-- Enlarging the upper constant. The same
triple measures work at all scales after this change. -/
theorem F5Star.enlarge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MetricSpace Y]
    {ν : Measure X} {m : Measure Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {s : X → Y → ℝ} {η C L c γ : ℝ}
    (h : F5Star s ν m Z W η C c γ) (hl : C ≤ L) : F5Star s ν m Z W η L c γ := by
  obtain ⟨δ,hδ,hs⟩ := h
  refine ⟨δ,hδ,fun r hr hrδ hd => ?_⟩
  obtain ⟨σ,he,hg⟩ := hs r hr hrδ hd
  refine ⟨σ,⟨he.measurable,he.mass,he.lower,?_,?_⟩,?_⟩
  · intro w hw A hA t ht
    exact (he.first w hw A hA t ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (zero_le_one.trans ht) _))) _)
  · intro w hw A hA
    exact (he.second w hw A hA).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _)
  · apply hg.mono
    intro z hz
    apply hz.mono
    intro p hp y v
    have h₁ := mul_le_mul_of_nonneg_right hl hr.le
    have h₂ := Real.rpow_nonneg (dist_nonneg (x := y) (y := v)) η
    exact ⟨(hp y v).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans p.2.2.property)) h₂),
      (hp y v).2.trans (mul_le_mul_of_nonneg_right h₁ h₂)⟩

namespace YoungStructure.Realization
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    {Z : Set X} {β C c γ η α : ℝ}

/-- The general displacement conditions.
The exact single-box construction works for any positive exponent
in the two weighted error bounds. -/
theorem conditions (U : Visits.Family T.F Z T.ν) (hz : MeasurableSet Z) (hp : 0 < T.ν Z)
    (hη : 0 < η) (hβ : 0 < β) (hw : β < 1/4) (hα : 0 < α)
    (hc : 0 < c) (hg : 0 < γ)
    (star : F5Star T.B.shift T.ν V.stableMeasure Z U.densities η C c γ) :
    Boxes.Conditions T.B T.F T.ν V.stableMeasure Z U (max 1 C) c γ (T.lam ^ η) β α := by
  have hC : 1 ≤ max 1 C := le_max_left _ _
  have h := V.singleBox hη (show β < 1 by linarith) (star.enlarge (le_max_right 1 C))
  obtain ⟨δ,hδ,hs⟩ := Boxes.one_bands h hC T.mass V.stable_mass α
  exact ⟨hz,hp,zero_lt_one.trans_le hC,hc,hg,h.coherence.factor.2,⟨hβ,hw⟩,hα,
    δ,hδ,fun r hr hrδ hd => ⟨_,hs r hr hrδ hd⟩⟩

end YoungStructure.Realization
end Flows.Framework
