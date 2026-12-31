module

public import Flows.Anosov.Equilibrium.AppendixProjectedRectangle
public import Flows.Anosov.Passages.PassageTravelStep

/-! # Open boxes and transitions near a common point -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}



/-- Open flow patch.
Allow the full time range of the chart over the interior of the label square. -/
def patch (U : Passage.Box A) :=
  U.b.source ∩ (fun p => (U.b p).1) ⁻¹' (interior (labels U) ×ˢ interior (labels U))

/-- Openness of each patch. -/
theorem patch_open (U : Passage.Box A) : IsOpen (patch U) :=
  U.b.continuousOn.fst.isOpen_inter_preimage U.b.open_source (isOpen_interior.prod isOpen_interior)

/-- Projection at an overlap point.
Flow for the height of the common point in the first chart. -/
theorem patch_projection {q : M} (hu : q ∈ patch U) (hv : q ∈ patch V) :
    ∃ r, LabelProjection U V (U.b q).2 (U.b q).1 r := by
  let p := (U.b q).1
  let T := (U.b q).2
  have he : A.act T (disk U.b p) = q :=
    (U.adapted.2.2.2.1 _ _ (U.b.map_source hu.1)).symm.trans (U.b.left_inv hu.1)
  have hd : (p,(0:ℝ)) ∈ Passage.domain A U.b V.b T :=
    ⟨(outer_origin U).target _ ⟨interior_subset hu.2.1,interior_subset hu.2.2⟩,
      show A.act T (disk U.b p) ∈ V.b.source by rw [he]; exact hv.1⟩
  have hp : Passage.flight A U.b V.b T (p,0) = V.b q := congrArg V.b he
  have hm := (Scales.flight_regular (U := U) (W := V) hd).continuousAt
  have hn : ∀ᶠ z in 𝓝 (p,(0:ℝ)), z ∈ Passage.domain A U.b V.b T ∧
      z.1 ∈ labels U ×ˢ labels U ∧
      (Passage.flight A U.b V.b T z).1 ∈ labels V ×ˢ labels V := by
    have ha := (Passage.open_domain A U.b V.b T).eventually_mem hd
    have hb := (continuousAt_fst (p := (p,(0:ℝ)))).preimage_mem_nhds
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hu.2.1) (mem_interior_iff_mem_nhds.mp hu.2.2))
    have hc := hm.fst.preimage_mem_nhds (show labels V ×ˢ labels V ∈
        𝓝 (Passage.flight A U.b V.b T (p,0)).1 by
      rw [hp]
      exact prod_mem_nhds (mem_interior_iff_mem_nhds.mp hv.2.1) (mem_interior_iff_mem_nhds.mp hv.2.2))
    exact ha.and (Filter.Eventually.and hb hc)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hn
  have h₁ {x} (hx : x ∈ ball p.1 r) := h _ (at_zero (p := p) hx (mem_ball_self hr))
  have h₂ {y} (hy : y ∈ ball p.2 r) := h _ (at_zero (p := p) (mem_ball_self hr) hy)
  exact ⟨r,hr,fun z hz => (h z hz).1,fun _ hx => (h₁ hx).2.1.1,fun _ hy => (h₂ hy).2.1.2,
    fun _ hx => (h₁ hx).2.2.1,fun _ hy => (h₂ hy).2.2.2⟩

end Flows.Anosov.Equilibrium
