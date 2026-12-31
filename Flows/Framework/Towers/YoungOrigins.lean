module

public import Flows.Framework.Towers.YoungStructure
public import Flows.Framework.Towers.CountAgreement
public import ErgodicTheory.Suspension.LongerReturns

/-! # Strip images and coinciding origins -/

@[expose] public section
open MeasureTheory Set
namespace Flows.Framework.YoungStructure
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] (T : YoungStructure ψ X Y ι)

/-- For Remark 2.2. Strip image. The whole future coordinate is
covered for each past in the image of the stable branch. -/
theorem strip_image (i : ι) :
    (fun p : X × Y => (T.F p.1,T.B.stable i p.2)) '' (T.A i ×ˢ univ) =
      univ ×ˢ range (T.B.stable i) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨z,v⟩,_,h⟩
    exact ⟨mem_univ _,v,congrArg Prod.snd h⟩
  rintro ⟨_,v,hv⟩
  exact ⟨(T.B.inverse i x,v),⟨T.strips.inside i x,mem_univ _⟩,
    Prod.ext (T.strips.right i x) hv⟩

/-- Zero shift. The real clock identity gives
one positive duration per strip, even on periodic orbits. -/
theorem zero_shift (h : ∀ x y, T.B.shift x y = 0) :
    T.b = T.u ∧ ∃ r : ι → ℝ, ∀ i, T.c ≤ r i ∧
      (∀ x ∈ T.A i, T.B.timeS x = r i) ∧ (∀ y, T.B.timeU i y = r i) := by
  have e (i : ι) (x : X) (hx : x ∈ T.A i) (y : Y) :
      T.B.timeS x = T.B.timeU i y := by
    rw [T.clock i x hx y,h,h,add_zero,sub_zero]
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show T.ν univ ≠ 0 by rw [T.mass]; simp)
  refine ⟨?_,fun i => T.B.timeU i T.start,fun i =>
    ⟨T.lowerU i _,fun z hz => e i z hz _,fun y => ?_⟩⟩
  · funext ⟨z,v⟩
    rw [T.origin,h,ψ.zero]
  exact (e i _ (T.strips.inside i x) y).symm.trans (e i _ (T.strips.inside i x) _)

/-- For Remark 2.2. Constant roof. A strip returning after
a fixed number of map steps has the corresponding elapsed time. -/
theorem constant_roof {P : Type*} (R : P → P) (d : ℝ) (n : ℕ) (p : P) :
    Tower.elapsed R (fun _ => d) n p = n*d := by
  simp [Tower.elapsed_eq]

end Flows.Framework.YoungStructure
