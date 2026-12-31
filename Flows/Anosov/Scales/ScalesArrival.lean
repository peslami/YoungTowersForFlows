module

public import Flows.Anosov.Scales.ScalesCarried
public import Flows.Anosov.Scales.ScalesProjectionTime

/-! # Elapsed times at the target disk -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {U W : Passage.Box A} {T r : ℝ} {p : ℝ × ℝ}

/-- Terminal disk point.
Subtract the terminal height after the integer flight. -/
theorem Band.end_disk (D : Band P m l) (hx : x ∈ Icc D.a D.b) (hy : y ∈ Icc D.c D.d) :
    |D.height x y| ≤ 2 ∧
    disk (D.S.W m).b (coord D.S.f m x,coord D.S.g m y) =
      A.act (-D.height x y) (A.act m (disk D.U.b (x,y))) := by
  let W := D.S.W m
  let z := A.act m (disk D.U.b (x,y))
  have he : z ∈ W.outerBox := by
    obtain ⟨_,_,_,_,hp⟩ := D.track
    exact ((hp x (D.first.ge hx) y (D.second hy)).2.2.1.1 m le_rfl)
  have hi : (W.b z).1 = (coord D.S.f m x,coord D.S.g m y) :=
    (D.realized hx hy).2.self_of_nhds
  refine ⟨(W.in_disk he).2,?_⟩
  rw [← hi]
  exact (W.project he).2.1

/-- Projected disk point.
Correct the projection time by the arrival height. -/
theorem Projects.end_disk (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r)
    (ho : flight A U.b W.b T ((x,y),0) ∈ closedBall (0:Coordinates) (2*W.r)) :
    ∃ s : ℝ, |s| ≤ 2 ∧
      disk W.b (firstMap A U.b W.b T (p,0) x,secondMap A U.b W.b T (p,0) y) =
        A.act s (A.act T (disk U.b (x,y))) := by
  let z := A.act T (disk U.b (x,y))
  have ht := at_zero (p := p) hx hy
  have he : z ∈ W.outerBox := ⟨(h ht).2,ho⟩
  refine ⟨-(W.b z).2,by rw [abs_neg]; exact (W.in_disk he).2,?_⟩
  rw [← h.read ht]
  exact (W.project he).2.1

/-- Timing of the carried point.
Combine both height corrections with the bounded flight. -/
theorem Band.arrival (D : Band P m l)
    (h : Projects (D.S.W m) W T p r) (hT : |T| ≤ H)
    (ho : ∀ z ∈ ball ((p,(0:ℝ)):Coordinates) r,
      flight A (D.S.W m).b W.b T z ∈ closedBall (0:Coordinates) (2*W.r))
    (hx : x ∈ Icc D.a D.b) (hy : y ∈ Icc D.c D.d)
    (hu : coord D.S.f m x ∈ ball p.1 r) (hv : coord D.S.g m y ∈ ball p.2 r) :
    ∃ τ : ℝ, |τ| ≤ H+4 ∧
      disk W.b (firstMap A (D.S.W m).b W.b T (p,0) (coord D.S.f m x),
        secondMap A (D.S.W m).b W.b T (p,0) (coord D.S.g m y)) =
      A.act τ (A.act m (disk D.U.b (x,y))) := by
  obtain ⟨hd,he⟩ := D.end_disk hx hy
  obtain ⟨s,hs,hf⟩ := h.end_disk hu hv (ho _ (at_zero hu hv))
  rw [he,A.add T,A.add s] at hf
  refine ⟨s+(T + -D.height x y),?_,hf⟩
  rw [abs_le] at hT hs hd ⊢
  constructor <;> linarith

end Flows.Anosov.Scales
