module

public import Flows.Framework.Plaques.OrbitWindow

/-! # Hölder observables along unstable plaques -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure

/-- Two futures on one unstable plaque.
The past is held fixed throughout the backward unit window. -/
theorem unstable_window (T : YoungStructure ψ X Y ι) (hf : HolderControl f β K)
    (hb : 0 < β) (hb' : β ≤ 1) (x z : X) (y : Y)
    {I : Set ℝ} (hn : I ⊆ Iio 0) (hi : I ⊆ Icc a (a+1)) :
    (∫ v in I, |f (ψ.act v (T.u (x,y))) - f (ψ.act v (T.u (z,y)))|^2) ≤
      (4*T.C*K)^2 * dist x z ^ (2*(T.ζ*β/2)) := by
  let _ := T.phase_borel
  by_cases he : x = z
  · subst z
    simp only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero]
    positivity
  obtain ⟨t,ht,hs⟩ := backward_window hn hi
  have hw := hf.window hb ψ (T.u (x,y)) (T.u (z,y)) 0 0 (-t) hs
  have ho := orbit_holder hf hb hb' T.constant T.distortion.exponent (dist_pos.mpr he)
    (T.future.2.2.2 x z) (fun g hg => T.estimates.unstable g hg x z y t ht)
  simp only [add_zero,orbitDifference,← ψ.add] at hw ho
  exact hw.trans ho

/-- Translation on one orbit. The time estimate
applies at every starting time, with both coordinates fixed. -/
theorem translation_window (T : YoungStructure ψ X Y ι) (hf : HolderControl f β K)
    (hb : 0 < β) (hb' : β ≤ 1) (x : X) (y : Y)
    {I : Set ℝ} (hi : I ⊆ Icc a (a+1)) (hs : |b| ≤ 1) :
    (∫ v in I, |f (ψ.act (v+b) (T.u (x,y))) - f (ψ.act v (T.u (x,y)))|^2) ≤
      (4*T.C*K)^2 * |b| ^ (2*(T.ζ*β/2)) := by
  let _ := T.phase_borel
  by_cases he : b = 0
  · subst b
    simp only [add_zero,sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero]
    positivity
  have hw := hf.window hb ψ (T.u (x,y)) (T.u (x,y)) b 0 a hi
  simp only [add_zero] at hw
  exact hw.trans (orbit_holder hf hb hb' T.constant T.distortion.exponent (abs_pos.mpr he)
    hs (fun g hg => T.estimates.shift g hg x y a b hs))

end YoungStructure
end Flows.Framework
