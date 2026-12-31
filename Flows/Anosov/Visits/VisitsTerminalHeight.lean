module

public import Flows.Anosov.Scales.ScalesFlightSides
public import Flows.Anosov.Passages.VisitsShifted

/-! # Strong unstable height after a passage -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l x y z t : ℝ} (Q : Band P n l)

/-- Transported disk point.
Read its two labels and its terminal height. -/
theorem disk_image (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    A.act n (disk Q.U.b (x,y)) =
      A.act (Q.height x y) (disk (Q.S.W n).b (coord Q.S.f n x,coord Q.S.g n y)) := by
  obtain ⟨hz,he⟩ := Q.realized hx hy
  have hp : A.act n (disk Q.U.b (x,y)) ∈ (Q.S.W n).b.source := hz.2
  have hd : (Q.S.W n).b (A.act n (disk Q.U.b (x,y))) =
      ((coord Q.S.f n x,coord Q.S.g n y),Q.height x y) :=
    Prod.ext he.self_of_nhds rfl
  have hm := (Q.S.W n).b.map_source hp
  rw [hd] at hm
  refine Eq.trans ?_ ((Q.S.W n).adapted.2.2.2.1 _ _ hm)
  rw [← hd,(Q.S.W n).b.left_inv hp]

variable (R : Heights A Q.U.b) (R' : Heights A (Q.S.W n).b)

/-- Arrival time.
Measure height from the terminal unstable origin. -/
def arrival (x y t : ℝ) :=
  t + R.u x y + Q.height x y - R'.u (coord Q.S.f n x) (coord Q.S.g n y)

/-- Constancy of the arrival time.
Apply horizontal side transport along each strong unstable arc. -/
theorem arrival_eq (hx : x ∈ Icc Q.a Q.b) (hz : z ∈ Icc Q.a Q.b)
    (hy : y ∈ Icc Q.c Q.d) (hi : Icc Q.a Q.b ⊆ R.I) (hj : y ∈ R.J)
    (hi' : coord Q.S.f n '' Icc Q.a Q.b ⊆ R'.I) (hj' : coord Q.S.g n y ∈ R'.J) :
    arrival Q R R' z y t = arrival Q R R' x y t := by
  have ha : R.u z y - R.u x y =
      -(∫ u in x..z, (A.coefficients Q.U.b).P u y) :=
    R.regular.unstable R.ha (hi hx) (hi hz) hj
  have hb : R'.u (coord Q.S.f n z) (coord Q.S.g n y) -
      R'.u (coord Q.S.f n x) (coord Q.S.g n y) =
      -(∫ u in coord Q.S.f n x..coord Q.S.f n z, (A.coefficients (Q.S.W n).b).P u
        (coord Q.S.g n y)) :=
    R'.regular.unstable R'.ha (hi' (mem_image_of_mem _ hx)) (hi' (mem_image_of_mem _ hz)) hj'
  rw [Q.horizontal_side hx hz hy] at ha
  unfold arrival
  linarith only [ha,hb]

/-- Strong unstable transport.
Use a single common final height for the whole interval. -/
theorem transport_strong (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d)
    (hi : Icc Q.a Q.b ⊆ R.I) (hj : y ∈ R.J)
    (hi' : coord Q.S.f n '' Icc Q.a Q.b ⊆ R'.I) (hj' : coord Q.S.g n y ∈ R'.J)
    (t : ℝ) : ∀ z ∈ Icc Q.a Q.b, A.act n (strong R ((z,y),t)) =
      strong R' ((coord Q.S.f n z,coord Q.S.g n y),arrival Q R R' x y t) := by
  intro z hz
  rw [← arrival_eq Q R R' (t := t) hx hz hy hi hj hi' hj']
  change A.act n (A.act t (A.act (R.u z y) (disk Q.U.b (z,y)))) =
    A.act (arrival Q R R' z y t) (A.act _ (disk (Q.S.W n).b _))
  rw [A.add t,A.add n,add_comm (n:ℝ),← A.add,disk_image Q hz hy,A.add,A.add]
  simp [arrival]

end Flows.Anosov.Visits
