module

public import Flows.Anosov.RelativeMotion.RelativeDensitySigned

/-! # Local densities of circuit time -/

@[expose] public section
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M}
    {U : Passage.Box A} {a b c d : ℝ}
    {P : Parameters A} {L ε u v w z : ℝ}

/-- Closed cell inclusion.
Pass from a nonempty half-open cell to its closure. -/
theorem cell_subset (hab : a < b) (hcd : c < d)
    (hi : Ioc a b ×ˢ Ioc c d ⊆ Ioc u v ×ˢ Ioc w z) :
    Icc a b ⊆ Icc u v ∧ Icc c d ⊆ Icc w z := by
  have h₁ : Ioc a b ⊆ Ioc u v := fun x hx => (@hi (x,d) ⟨hx,right_mem_Ioc.mpr hcd⟩).1
  have h₂ : Ioc c d ⊆ Ioc w z := fun x hx => (@hi (b,x) ⟨right_mem_Ioc.mpr hab,hx⟩).2
  obtain ⟨hb,ha⟩ := (Ioc_subset_Ioc_iff hab).mp h₁
  obtain ⟨hd,hc⟩ := (Ioc_subset_Ioc_iff hcd).mp h₂
  exact ⟨Icc_subset_Icc ha hb,Icc_subset_Icc hc hd⟩

/-- Local circuit density.
Extend the signed content and return to closed rectangles. -/
theorem Dominated.local_density {B : ∀ U ∈ P.s, MeasuredBox μ U}
    (h : Dominated P (fun U hU => (B U hU).m) ε L) (hL : 0 ≤ L)
    (hU : U ∈ P.s)
    (hI : Icc u v ⊆ ball (0:ℝ) U.r) (hJ : Icc w z ⊆ ball (0:ℝ) U.r)
    (hu : v-u < ε) (hw : z-w < ε) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ Integrable f (B U hU).m ∧ (∀ p, |f p| ≤ L) ∧
      ∀ a b c d : ℝ, a < b → c < d → Icc a b ⊆ Icc u v → Icc c d ⊆ Icc w z →
        (A.coefficients U.b).time a b c d = ∫ p in Icc a b ×ˢ Icc c d, f p ∂(B U hU).m := by
  let m := (B U hU).m
  let := (B U hU).finite
  let F := fun p : ℝ × ℝ => (A.coefficients U.b).time 0 p.1 0 p.2
  let S := Ioc u v ×ˢ Ioc w z
  have hF : ∀ a b c d : ℝ, a < b → c < d → Ioc a b ×ˢ Ioc c d ⊆ S →
      |F (b,d) - F (a,d) - (F (b,c) - F (a,c))| ≤ L * m.real (Ioc a b ×ˢ Ioc c d) := by
    intro a b c d hab hcd hs
    obtain ⟨hi,hj⟩ := cell_subset hab hcd hs
    have ha := hi (left_mem_Icc.mpr hab.le)
    have hb := hi (right_mem_Icc.mpr hab.le)
    have hc := hj (left_mem_Icc.mpr hcd.le)
    have hd := hj (right_mem_Icc.mpr hcd.le)
    have i := hI.trans (inner_labels U)
    have j := hJ.trans (inner_labels U)
    have he := h U hU a b c d hab hcd (by linarith [ha.1,hb.2]) (by linarith [hc.1,hd.2])
      (hi.trans hI) (hj.trans hJ)
    have hh := circuit_increment (i ha) (i hb) (j hc) (j hd)
    refine (congrArg abs hh).trans_le ?_
    dsimp only [m,Measure.real] at he ⊢
    rwa [← measure_congr (cell_ae (B U hU) hab.le hcd.le (hi.trans i) (hj.trans j))]
  obtain ⟨σ,hσ,hb⟩ := extend_increments F S m hL hF
  obtain ⟨f,hf,hg,hf',he⟩ := density_signed (m := m) σ hL hb
  refine ⟨f,hf,hg,hf',?_⟩
  intro a b c d hab hcd hi hj
  have ha := hi (left_mem_Icc.mpr hab.le)
  have hb' := hi (right_mem_Icc.mpr hab.le)
  have hc := hj (left_mem_Icc.mpr hcd.le)
  have hd := hj (right_mem_Icc.mpr hcd.le)
  have i := hI.trans (inner_labels U)
  have j := hJ.trans (inner_labels U)
  have hs : Ioc a b ×ˢ Ioc c d ⊆ S :=
    prod_mono (Ioc_subset_Ioc ha.1 hb'.2) (Ioc_subset_Ioc hc.1 hd.2)
  have ht := circuit_increment (i ha) (i hb') (j hc) (j hd)
  have hm := cell_ae (B U hU) hab.le hcd.le (hi.trans i) (hj.trans j)
  rw [Measure.restrict_congr_set hm]
  exact ht.symm.trans ((hσ a b c d hab hcd hs).symm.trans
    (he _ (measurableSet_Ioc.prod measurableSet_Ioc)))

end Flows.Anosov.Relative
