module

public import Flows.Framework.ReturnMaps.AlignmentBounds
public import Flows.Framework.ReturnMaps.AlignedClocks

/-! # Origins on the symbolic rectangle

The section projection can identify distinct symbolic pasts. The
return on the product is specified directly by prepending the
departure label and advancing the future.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
variable [Countable ι] [MeasurableSingletonClass ι]

/-- Symbolic return rectangle. The return
time here is measured between actual section points. -/
def rectangle (D : MapSection P X ι) : RectangleReturn ψ X (ℕ → ι) ι where
  point := P.embed ∘ D.point
  R := forward D.F D.label
  t p := elapsed P.f P.τ (D.length (D.label p.1)) (D.point p)
  strip i := {x | D.label x = i}
  F := D.F
  e := prepend
  point_measurable := P.embedding.comp D.chart
  map_measurable := measurable_forward D.future D.symbol
  time_measurable := by
    have ht : Measurable fun p : ℕ × S => elapsed P.f P.τ p.1 p.2 :=
      measurable_from_prod_countable_right (measurable_elapsed P.map_measurable P.roof_measurable)
    have hn : Measurable D.length := measurable_of_countable _
    exact ht.comp ((hn.comp (D.symbol.comp measurable_fst)).prodMk D.chart)
  branch i x hx y := by
    change D.label x = i at hx
    simp only [forward,hx]
  returns i x _ y := by
    exact (P.hits _ _).trans (congrArg P.embed (D.hit x y))

/-- Series alignment. The reference future,
reference past and real offset are arbitrary. The two sums give
the same return correction with the indicated order of points. -/
noncomputable def Variation.alignment (h : Variation D C α)
    (x₀ : X) (y₀ : ℕ → ι) (offset : ℝ) : Alignment D.rectangle where
  s x y v := roofSum P.f P.τ (D.point (x,y)) (D.point (x,v))
  u y x z := roofSum D.prev P.τ (D.prev (D.point (z,y))) (D.prev (D.point (x,y)))
  stable_measurable := (measurable_roofSum P.map_measurable P.roof_measurable).comp
    ((D.chart.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (D.chart.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  unstable_measurable := (measurable_roofSum D.past P.roof_measurable).comp
    (((D.past.comp D.chart).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).prodMk
      ((D.past.comp D.chart).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
  K := C * (1-α)⁻¹
  stable_bound x y v := (h.stable_sum x y v).2
  unstable_bound y x z := (h.past_sum x z y).2
  stable_add x y v w := roofSum_add (h.stable_sum x y v).1 (h.stable_sum x v w).1
  unstable_add y x z a := by
    rw [add_comm]
    exact roofSum_add (h.past_sum z a y).1 (h.past_sum x z y).1
  stable_return i x hx y v := by
    change D.label x = i at hx
    have he := roofSum_forward (h.stable_sum x y v).1 (D.length (D.label x))
    rw [D.hit,D.hit] at he
    subst i
    exact he
  unstable_return i x z hx hz y := by
    change D.label x = i at hx
    change D.label z = i at hz
    have he := roofSum_backward D.inverse (h.past_sum x z y).1 (D.length i)
    have h1 := D.hit x y
    have h2 := D.hit z y
    rw [hx] at h1
    rw [hz] at h2
    rw [h1,h2] at he
    simpa only [rectangle,hx,hz] using he
  x₀ := x₀
  y₀ := y₀
  offset := offset

end MapSection
end Flows.Framework
