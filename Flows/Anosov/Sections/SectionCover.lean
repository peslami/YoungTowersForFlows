module

public import Flows.Anosov.Sections.SectionTube
public import Flows.Anosov.Sections.SectionIntervals

/-! # Coverage by closed first-return strips -/

@[expose] public section
open Set MeasureTheory Filter
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {J : Set ℝ} {a d ε T x y u w : ℝ}

namespace TwoSided
variable (h : A.TwoSided b (Icc a d) J ε)
include h

/-- Domain of the branches.
One first return is enough for membership in a complete strip. -/
theorem mem_strip (had : a < d) (hx : x ∈ Icc a d) (hy : y ∈ J)
    (hu : u ∈ Icc a d) (hw : w ∈ J) (hl : A.Link b (Icc a d) J x y u w) :
    x ∈ ⋃₀ A.returnStrips b (Icc a d) J := by
  obtain ⟨B,Y,hB,hY,hx',_,hI,hJ,hr⟩ := h.strip had hx hy hu hw hl
  exact ⟨B '' Icc a d,⟨⟨B,Y,hB,hY,hI,hJ,rfl,hr⟩⟩,u,hu,hx'⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {m : Measure (ℝ × ℝ)} {r : ℝ}

/-- Full coverage in the first marginal.
The transverse measure is restricted to the rectangle before
taking its marginal. The intervals themselves include all endpoints. -/
theorem cover (had : a < d) (hc : IsCompact J) (hb : A.Adapted b)
    (hi : Transverse.InBox μ b m) (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hr : 0 < r) (hu : (Icc a d ×ˢ J) ×ˢ Icc (0:ℝ) r ⊆ b.target)
    (ht : 0 < T) (hg : A.Excludes (disk b '' (Icc a d ×ˢ J)) T) :
    ∀ᵐ z ∂(m.restrict (Icc a d ×ˢ J)).fst, z ∈ ⋃₀ A.returnStrips b (Icc a d) J := by
  have hd := (isCompact_Icc (a := a) (b := d)).prod hc
  have hd' : ContinuousOn (disk b) (Icc a d ×ˢ J) :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) h.target
  have hs := (hd.image_of_continuousOn hd').isClosed
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp
  have hm : MeasurableSet (⋃₀ A.returnStrips b (Icc a d) J) := by
    apply MeasurableSet.sUnion (h.countable_strips had hj)
    rintro S ⟨P⟩
    obtain ⟨l,v,_,rfl⟩ := P.closed_interval h had hj
    exact measurableSet_Icc
  apply (ae_map_iff measurable_fst.aemeasurable hm).mpr
  filter_upwards [ae_restrict_mem hd.measurableSet,ae_reaches hb hi hv hd hr hu T] with z hz he
  have he' := (hg.afterTime hs ht (mem_image_of_mem _ hz)).2.1 he.1
  obtain ⟨⟨u,w⟩,hw,hw'⟩ := he'.2.1
  exact h.mem_strip had hz.1 hz.2 hw.1 hw.2 ⟨_,he',hw'.symm⟩

end TwoSided
end Flows.Anosov.Flow
