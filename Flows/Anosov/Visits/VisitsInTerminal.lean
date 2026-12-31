module

public import Flows.Anosov.Visits.VisitsTerminalDiameter

/-! # Location in the terminal family -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l r x y t : ℝ}

/-- Coordinates of the reference point.
Read the final labels and height of a disk point. -/
theorem terminal_disk (Q : Band P n l) (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    ((coord Q.S.f n x,coord Q.S.g n y),Q.height x y) ∈
      closedBall (0:Coordinates) (2*(Q.S.W n).r) := by
  have he : (Q.S.W n).b (A.act n (disk Q.U.b (x,y))) =
      ((coord Q.S.f n x,coord Q.S.g n y),Q.height x y) :=
    Prod.ext (Q.realized hx hy).2.self_of_nhds rfl
  rw [← he]
  obtain ⟨_,_,_,_,h⟩ := Q.track
  exact ((h x (Q.first.ge hx) y (Q.second hy)).2.2.1.1 n le_rfl).2

variable [MeasurableSpace M]

/-- Family membership.
Verify the radius and lower width conditions at the terminal point. -/
theorem in_terminal (Q : Band P n l) (R : Heights A Q.U.b)
    (R' : Heights A (Q.S.W n).b) (ν : Measure ℝ)
    (hi : R'.I = labels (Q.S.W n)) (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d)
    (ht : t + R.u x y = 0) {D : Set ℝ}
    (h₁ : Ioo Q.a Q.b ⊆ D) (h₂ : D ⊆ Icc Q.a Q.b) (hm : MeasurableSet D)
    (hw : ∀ u ∈ Icc Q.a Q.b, dist (coord Q.S.f n u) (coord Q.S.f n x) < r) :
    TerminalFamily R' ν (closedBall (0:Coordinates) (2*(Q.S.W n).r)) r l
      (arcMeasure ν (coord Q.S.f n '' D)
        (fun z => strong R' ((z,coord Q.S.g n y),arrival Q R R' x y t))) := by
  obtain ⟨hm',hh⟩ := terminal_interval Q h₁ h₂ hm
  refine ⟨_,terminal_disk Q hx hy,_,?_,hm',?_,hh,?_⟩
  · rw [hi]
    rintro _ ⟨u,hu,rfl⟩
    exact (full_coord Q.track le_rfl (Q.first.ge (h₂ hu)) (Q.second hy)).1
  · rintro _ ⟨u,hu,rfl⟩
    exact hw u (h₂ hu)
  simp only [arrival,ht,zero_add]

end Flows.Anosov.Visits
