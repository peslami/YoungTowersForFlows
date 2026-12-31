module

public import Flows.Anosov.Sections.SectionCover
public import Flows.Anosov.Sections.SectionBorelOrigins
public import Flows.Anosov.Sections.SectionPrescribedReturns

/-! # The two clocks on first-return intervals -/

@[expose] public section
open Set Function MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {S I J : Set ℝ} {c L T ε ρ : ℝ}

/-- Reading a first visit above a cutoff.
The cutoff can be strictly below the actual first visit. -/
theorem FirstPositive.read {D : Set M} {x : M} {s : ℝ}
    (h : A.FirstPositive D x s) (hd : IsClosed D) (hc : 0 < c) (hs : c ≤ s) :
    A.afterTime D c x = s := by
  have hl := least_afterTime hd (show x ∈ A.reaches D c from ⟨s,hs,h.2.1⟩)
  exact le_antisymm (hl.2 ⟨hs,h.2.1⟩)
    (le_of_not_gt fun hlt => h.2.2 _ ⟨hc.trans_le hl.1.1,hlt⟩ hl.1.2)

/-- Branch contractions.
Use the reversed first visit for the inverse future map. -/
theorem ReturnBranch.contractions (P : A.ReturnBranch b I J S)
    (hi : I.Nonempty) (hj : J.Nonempty) (hf : A.Shrinks b I J ρ)
    (hg : A.backward.Shrinks (reverseBox b) J I ρ) :
    (∀ x ∈ I, ∀ z ∈ I, dist (P.B x) (P.B z) ≤ ρ * dist x z) ∧
    (∀ y ∈ J, ∀ v ∈ J, dist (P.Y y) (P.Y v) ≤ ρ * dist y v) := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨w,hw⟩ := hj
  have hB : MapsTo P.B I I := fun _ hx => interior_subset (P.inside hx)
  have hY : MapsTo P.Y J J := fun _ hy => interior_subset (P.across hy)
  exact ⟨fun x hx z hz => hg _ (hY hw) _ hx _ hz _ hw _ (hB hx) _ (hB hz)
    ((P.returns x hx w hw).reverse (hB hx) hw hx (hY hw))
    ((P.returns z hz w hw).reverse (hB hz) hw hz (hY hw)),
    fun y hy v hv => hf _ (hB hu) _ hy _ hv _ hu _ (hY hy) _ (hY hv)
      (P.returns u hu y hy) (P.returns u hu v hv)⟩

namespace Heights
variable (R : Heights A b)

/-- Stable clock. Fix the reference past. -/
def futureTime (c x : ℝ) :=
  A.afterTime (uncurry R.oS '' (R.I ×ˢ R.J)) c (R.oS x R.d)

/-- Unstable clock. Fix the reference
arrival future and evaluate at its inverse in the chosen strip. -/
def pastTime (c : ℝ) (P : A.ReturnBranch b R.I R.J S) (y : ℝ) :=
  A.afterTime (uncurry R.oU '' (R.I ×ˢ R.J)) c (R.oU (P.B R.a) y)

/-- Continuous origins.
All endpoints are included in the domain. -/
theorem origin_continuity (hs : IsCompact (R.I ×ˢ R.J)) :
    ContinuousOn (uncurry R.oS) (R.I ×ˢ R.J) ∧
    ContinuousOn (uncurry R.oU) (R.I ×ˢ R.J) := by
  have hd : ContinuousOn (disk b) (R.I ×ˢ R.J) :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) R.target
  obtain ⟨hs',hu,_⟩ := R.borel_origins hs
  exact ⟨A.joint.comp_continuousOn (hs'.prodMk hd),A.joint.comp_continuousOn (hu.prodMk hd)⟩

/-- Borel clocks in their own coordinates. -/
theorem clocks_measurable [MeasurableSpace M] [BorelSpace M]
    (hs : IsCompact (R.I ×ˢ R.J)) (P : A.ReturnBranch b R.I R.J S) (c : ℝ) :
    Measurable (fun x : R.I => R.futureTime c x) ∧
    Measurable (fun y : R.J => R.pastTime c P y) := by
  obtain ⟨hb,hu⟩ := R.origin_continuity hs
  refine ⟨(A.afterTime_measurable (hs.image_of_continuousOn hb).isClosed c).comp ?_,
    (A.afterTime_measurable (hs.image_of_continuousOn hu).isClosed c).comp ?_⟩
  · exact (hb.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨x.property,R.hd⟩)).measurable
  exact (hu.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    (fun y => ⟨interior_subset (P.inside R.ha),y.property⟩)).measurable

end Heights
end Flows.Anosov.Flow
