module

public import Flows.Anosov.Visits.VisitsSubdivision
public import Flows.Anosov.Visits.VisitsBlend

/-! # Local normalized measures for the pieces of a long unstable arc -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

open Set MeasureTheory Real
open scoped ENNReal
open Flows.Anosov.Flow Relative Records Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : Parameters A} {l : ℝ}

/-- Normalized pieces of a strong unstable arc.
The scale is uniform over the whole atlas. Each piece carries the
normalized restriction of its own box marginal in the unstable coordinate.
The masses of the pieces can be assigned after choosing the subdivision. -/
theorem arc_pieces (B : ∀ U ∈ P.s, MeasuredBox μ U) (hl : 0 < l) :
    ∃ m ∈ Ioc 0 l, ∀ S r, A.hasArcLength r S → l ≤ r →
      ∃ n : ℕ, 0 < n ∧ ∃ (W : Fin n → Set M) (ν : Fin n → Measure M),
        S = ⋃ i, W i ∧ m ≤ r/n ∧
        (∀ i, A.hasArcLength (r/n) (W i) ∧ ν i (W i) = 1 ∧ ν i univ = 1 ∧
          GeometricArcs B m (ν i) ∧ ∃ U, ∃ hU : U ∈ P.s, W i ⊆ U.outerBox ∧
            ∃ p ∈ W i, ν i = segmentMeasure U (B U hU).ν (W i) p) ∧
        ∀ w : Fin n → ℝ≥0∞, ∑ i, w i = 1 →
          Blend (GeometricArcs B m) (Measure.sum (fun i => w i • ν i)) := by
  obtain ⟨R,hR,hc⟩ := cover_core P.cover
  let m := min l (R/2)
  have hm : 0 < m := lt_min hl (half_pos hR)
  refine ⟨m,⟨hm,min_le_left _ _⟩,?_⟩
  intro S r h hr
  obtain ⟨n,hn,d,hd,he,f,hf,hf'⟩ := subdivide h hR
  have hd' : m ≤ d := (min_le_min hr le_rfl).trans hd.1
  have he' : r/n = d := by rw [← he,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  let W (i : Fin n) := f '' Icc (i.val*d) ((i.val+1:ℝ)*d)
  choose U hU hW using fun i => hc (W i) d (hf' i) hd.2
  choose p hp using fun i => (hf' i).compact.2
  have hs (i) : W i ⊆ (U i).outerBox :=
    (hW i).trans ((U i).core_inner.trans (U i).inner_outer)
  let ν (i : Fin n) := segmentMeasure (U i) (B (U i) (hU i)).ν (W i) (p i)
  have hg (i) : GeometricArcs B m (ν i) :=
    Or.inr ⟨U i,hU i,W i,hs i,d,hd',hf' i,p i,hp i,rfl⟩
  refine ⟨n,hn,W,ν,hf,hd'.trans he'.symm.le,?_,fun w hw => ⟨n,w,ν,hw,hg,rfl⟩⟩
  intro i
  obtain ⟨h₁,h₂⟩ := segment_mass (B (U i) (hU i)) (hf' i) (hs i) (hp i) (hm.trans_le hd')
  rw [he']
  exact ⟨hf' i,h₂,h₁,hg i,U i,hU i,hs i,p i,hp i,rfl⟩

end Flows.Anosov.Visits
