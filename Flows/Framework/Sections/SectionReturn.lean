module

public import Flows.Framework.ReturnMaps.AlignedClocks
public import ErgodicTheory.Suspension.LongerReturns

/-! # From a section map to the rectangle return

For each future the number of section steps is the indicated strip
length. The chart inverse can be extended arbitrarily off the rectangle.
The formulas below use it on the rectangle whenever a strip is specified.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {X Y M ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    {ψ : BorelFlow M}
open Tower
variable {S : Type*} [MeasurableSpace S]

/-- Section. The flow at the given roof carries
the embedded point to the next section point. -/
structure SectionMap (ψ : BorelFlow M) (S : Type*) [MeasurableSpace S] where
  f : S → S
  τ : S → ℝ
  embed : S → M
  map_measurable : Measurable f
  roof_measurable : Measurable τ
  embedding : Measurable embed
  step : ∀ p, ψ.act (τ p) (embed p) = embed (f p)

variable {P : SectionMap ψ S}

/-- Successive section hits. The elapsed time is
the sum of the roof from the initial hit through the last departure. -/
theorem SectionMap.hits (P : SectionMap ψ S) (n : ℕ) (p : S) :
    ψ.act (elapsed P.f P.τ n p) (P.embed p) = P.embed (P.f^[n] p) := by
  induction n generalizing p with
  | zero => exact ψ.zero _
  | succ n ih =>
    rw [elapsed,add_comm,ψ.add,P.step,iterate_succ_apply,ih]

/-- Chart of the returning rectangle. The
return length is represented on the space of futures and takes the
prescribed value on each strip. The rectangle need not be a section
of first returns. -/
structure ReturnChart (P : SectionMap ψ S) (X Y ι : Type*) [MeasurableSpace X]
    [MeasurableSpace Y] where
  point : X × Y → S
  coords : S → X × Y
  left : LeftInverse coords point
  chart : Measurable point
  inverse : Measurable coords
  strip : ι → Set X
  F : X → X
  e : ι → Y → Y
  n : X → ℕ
  length : ι → ℕ
  index : Measurable n
  positive : ∀ i, 0 < length i
  constant : ∀ i x, x ∈ strip i → n x = length i
  branch : ∀ i x, x ∈ strip i → ∀ y,
    P.f^[length i] (point (x,y)) = point (F x,e i y)

namespace ReturnChart
variable (D : ReturnChart P X Y ι)

/-- Induced point. Advance in the section before
applying the inverse chart. -/
def hit (p : X × Y) : S := P.f^[D.n p.1] (D.point p)

/-- Total section time. The roof may vary
between the intermediate section hits. -/
def time (p : X × Y) : ℝ := elapsed P.f P.τ (D.n p.1) (D.point p)

/-- Measurable induced data. Separate the countably
many possible return lengths. -/
theorem measurable : Measurable D.hit ∧ Measurable D.time := by
  have hf : Measurable fun p : ℕ × S => P.f^[p.1] p.2 :=
    measurable_from_prod_countable_right fun n => P.map_measurable.iterate n
  have ht : Measurable fun p : ℕ × S => elapsed P.f P.τ p.1 p.2 :=
    measurable_from_prod_countable_right (measurable_elapsed P.map_measurable P.roof_measurable)
  have hm := (D.index.comp measurable_fst).prodMk D.chart
  exact ⟨hf.comp hm,ht.comp hm⟩

/-- Hit in the chart. The section image belongs to
the rectangle for every departure on a strip. -/
theorem hit_eq (i : ι) (x : X) (hx : x ∈ D.strip i) (y : Y) :
    D.hit (x,y) = D.point (D.F x,D.e i y) := by
  change P.f^[D.n x] _ = _
  rw [D.constant i x hx,D.branch i x hx]

/-- Flow return in product coordinates. This
supplies the rectangle data used for the alignment construction. -/
def rectangle : RectangleReturn ψ X Y ι where
  point := P.embed ∘ D.point
  R := D.coords ∘ D.hit
  t := D.time
  strip := D.strip
  F := D.F
  e := D.e
  point_measurable := P.embedding.comp D.chart
  map_measurable := D.inverse.comp D.measurable.1
  time_measurable := D.measurable.2
  branch i x hx y := by rw [comp_apply,D.hit_eq i x hx,D.left _]
  returns i x hx y := by
    change ψ.act (elapsed P.f P.τ (D.n x) (D.point (x,y))) (P.embed (D.point (x,y))) =
      P.embed (D.point (D.coords (D.hit (x,y))))
    rw [P.hits,D.constant i x hx,D.branch i x hx,D.hit_eq i x hx,D.left _]

/-- Lower bound before alignment. A return contains
at least one section step. -/
theorem time_lower {c : ℝ} (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p)
    (i : ι) (x : X) (hx : x ∈ D.strip i) (y : Y) : c ≤ D.time (x,y) := by
  change c ≤ elapsed P.f P.τ (D.n x) _
  rw [elapsed_eq,D.constant i x hx]
  refine le_trans ?_ (Finset.sum_le_sum (fun j _ => ht (P.f^[j] (D.point (x,y)))))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_mul_of_one_le_left hc.le (by exact_mod_cast D.positive i)

end ReturnChart
end Flows.Framework
