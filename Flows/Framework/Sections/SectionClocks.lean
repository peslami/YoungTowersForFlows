module

public import Flows.Framework.Sections.SectionDepth
public import Flows.Framework.ReturnMaps.RoofSeries

/-! # Aligning an arbitrary returning product in a section -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]
variable {M ι : Type*} [MeasurableSpace M] [MeasurableSpace X] [MeasurableSpace Y]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {D : ReturnChart P X Y ι}
    {g : S → S} {K : ℝ}
namespace ReturnChart

/-- Section alignment series. For the backward sum
exchange the two points and start at the preceding hit. The common bound
is the bound at depth zero in (Q2) times the diameter of the rectangle. -/
structure Series (D : ReturnChart P X Y ι) (g : S → S) (K : ℝ) : Prop where
  measurable : Measurable g
  inverse : LeftInverse g P.f
  stable : ∀ x y v, Summable (roofDiff P.f P.τ (D.point (x,y)) (D.point (x,v))) ∧
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v))| ≤ K
  unstable : ∀ y x z, Summable (roofDiff g P.τ (g (D.point (z,y))) (g (D.point (x,y)))) ∧
    |roofSum g P.τ (g (D.point (z,y))) (g (D.point (x,y)))| ≤ K

/-- Origins from flight differences. Each strip has
one return length. No symbolic model of the past or minimum spacing of
successive hits is needed for the two alignment cocycles. -/
def Series.alignment (h : D.Series g K) (x₀ : X) (y₀ : Y) (U : ℝ) : Alignment D.rectangle where
  s x y v := roofSum P.f P.τ (D.point (x,y)) (D.point (x,v))
  u y x z := roofSum g P.τ (g (D.point (z,y))) (g (D.point (x,y)))
  stable_measurable := (measurable_roofSum P.map_measurable P.roof_measurable).comp
    ((D.chart.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (D.chart.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  unstable_measurable := (measurable_roofSum h.measurable P.roof_measurable).comp
    (((h.measurable.comp D.chart).comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).prodMk
      ((h.measurable.comp D.chart).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
  K := K
  stable_bound x y v := (h.stable x y v).2
  unstable_bound y x z := (h.unstable y x z).2
  stable_add x y v w := roofSum_add (h.stable x y v).1 (h.stable x v w).1
  unstable_add y x z a := by
    rw [add_comm]
    exact roofSum_add (h.unstable y z a).1 (h.unstable y x z).1
  stable_return i x hx y v := by
    have he := roofSum_forward (h.stable x y v).1 (D.length i)
    rw [D.branch i x hx y,D.branch i x hx v] at he
    simpa only [rectangle,time,D.constant i x hx] using he
  unstable_return i x z hx hz y := by
    have he := roofSum_backward h.inverse (h.unstable y x z).1 (D.length i)
    rw [D.branch i z hz y,D.branch i x hx y] at he
    simpa only [rectangle,time,D.constant i x hx,D.constant i z hz] using he
  x₀ := x₀
  y₀ := y₀
  offset := U

end ReturnChart
end Flows.Framework
