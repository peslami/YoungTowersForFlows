module

public import Flows.Framework.Mixing.Main
public import Flows.Framework.Criteria.WordComparison

/-! # The roof when the displacement vanishes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)

/-- Future correction.
Keep one past fixed throughout the construction. -/
def correction (x : X) := T.B.shift x y₀

/-- Strip time.
Use the same reference future on every stable plaque. -/
def duration (i : ι) :=
  T.B.timeU i y₀ + T.B.shift x₀ (T.B.stable i y₀) - T.B.shift x₀ y₀

variable (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
include h

/-- Separation of the shift.
The remaining term is constant on each unstable plaque. -/
theorem separate (x : X) (y : Y) :
    T.B.shift x y = correction T y₀ x + (T.B.shift x₀ y - T.B.shift x₀ y₀) := by
  have he := h x₀ x y₀ y
  unfold displacement at he
  unfold correction
  linarith

/-- For Proposition 4.6. Roof identity on each departure strip.
Evaluate the clock identity at the chosen past. -/
theorem roof (i : ι) (x : X) (hx : x ∈ T.A i) :
    T.B.timeS x = duration T x₀ y₀ i + correction T y₀ (T.F x) - correction T y₀ x := by
  rw [T.clock i x hx y₀,separate T x₀ y₀ h (T.F x) _]
  unfold duration correction
  ring

/-- Lower bounds persist.
A smaller strip time would force the bounded correction
to decrease without bound on repeated inverse images. -/
theorem duration_lower {l : ℝ} (hl : ∀ x ∈ ⋃ i, T.A i, l ≤ T.B.timeS x) (i : ι) :
    l ≤ duration T x₀ y₀ i := by
  obtain ⟨K,hK⟩ := T.bounded
  have he (n : ℕ) (x : X) : n*(l-duration T x₀ y₀ i) ≤ correction T y₀ x + K := by
    induction n generalizing x with
    | zero => simpa [correction] using (neg_le_iff_add_nonneg.mp (abs_le.mp (hK x y₀)).1)
    | succ n ih =>
      have ha := T.strips.inside i x
      have hb := hl _ (mem_iUnion.mpr ⟨i,ha⟩)
      rw [roof T x₀ y₀ h i _ ha,T.strips.right] at hb
      push_cast
      linarith [ih (T.B.inverse i x)]
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt ((correction T y₀ x₀ + K)/(l-duration T x₀ y₀ i))
  exact (he n x₀).not_gt ((div_lt_iff₀ (sub_pos.mpr hh)).mp hn)

/-- Word duration.
Sum in the order of the successive departures. -/
theorem word (w : List ι) (x : X) (hx : x ∈ wordStrip T.F T.A w) :
    elapsed T.F T.B.timeS w.length x = (w.map (duration T x₀ y₀)).sum +
      correction T y₀ (T.F^[w.length] x) - correction T y₀ x := by
  induction w with
  | nil => simp [elapsed]
  | cons i w ih =>
    rw [List.length_cons,elapsed_last,ih hx.2,roof T x₀ y₀ h i _ hx.1,
      iterate_succ_apply',List.map_cons,List.sum_cons]
    ring

end
end Flows.Framework.YoungStructure.Obstruction
