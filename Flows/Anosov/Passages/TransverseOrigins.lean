module

public import Flows.Anosov.Passages.TransverseShiftHeight
public import Flows.Anosov.Geometry.HeightsAdapted

/-! # Measurable extensions of the strong origins -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow

/-- Measurability of a variable integral.
Express an oriented line integral by measurable functions of the parameters. -/
theorem measurable_line {f : Coordinates → ℝ} {u v : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => ∫ t in u z..v z, f (z,t)) := by
  have main {a d : ℝ × ℝ → ℝ} (ha : Measurable a) (hd : Measurable d) :
      Measurable (fun z => ∫ t in Ioc (a z) (d z), f (z,t)) := by
    let S := {p : Coordinates | p.2 ∈ Ioc (a p.1) (d p.1)}
    have hs : MeasurableSet S :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hd.comp measurable_fst))
    have he : (fun z => ∫ t in Ioc (a z) (d z), f (z,t)) =
        fun z => ∫ t, S.indicator f (z,t) := by
      funext z
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    rw [he]
    exact (hf.indicator hs).stronglyMeasurable.integral_prod_right'.measurable
  exact (main hu hv).sub (main hv hu)

variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

set_option maxHeartbeats 400000 in
/-- Measurable origins.
Use the line integral expressions for both orders of the strong sides. -/
theorem measurable_origins (R : Heights A b) :
    (∃ g : ℝ × ℝ → ℝ, Measurable g ∧ EqOn g (Function.uncurry R.u) (R.I ×ˢ R.J)) ∧
    (∃ g : ℝ × ℝ → ℝ, Measurable g ∧ EqOn g (Function.uncurry R.s) (R.I ×ˢ R.J)) := by
  classical
  let B := R.I ×ˢ R.J
  let P := B.piecewise (Function.uncurry (A.coefficients b).P) (fun _ => 0)
  let Q := B.piecewise (Function.uncurry (A.coefficients b).Q) (fun _ => 0)
  have hc := R.adapted.continuous_coefficients R.target
  have hm : MeasurableSet B := R.first.measurableSet.prod R.second.measurableSet
  have hp : Measurable P := hc.first.measurable_piecewise continuousOn_const hm
  have hq : Measurable Q := hc.second.measurable_piecewise continuousOn_const hm
  have hP (x y : ℝ) (hx : x ∈ R.I) (hy : y ∈ R.J) :
      (∫ t in R.a..x, P (t,y)) = ∫ t in R.a..x, (A.coefficients b).P t y :=
    intervalIntegral.integral_congr fun _ ht => piecewise_eq_of_mem B _ _
      (show (_,y) ∈ B from ⟨R.first.uIcc_subset R.ha hx ht,hy⟩)
  have hQ (x y : ℝ) (hx : x ∈ R.I) (hy : y ∈ R.J) :
      (∫ t in R.d..y, Q (x,t)) = ∫ t in R.d..y, (A.coefficients b).Q x t :=
    intervalIntegral.integral_congr fun _ ht => piecewise_eq_of_mem B _ _
      (show (x,_) ∈ B from ⟨hx,R.second.uIcc_subset R.hd hy ht⟩)
  constructor
  · refine ⟨fun z => R.h - (∫ t in R.d..z.2, Q (R.a,t)) - (∫ t in R.a..z.1, P (t,z.2)),?_,?_⟩
    · exact (measurable_const.sub (measurable_line
        (hq.comp (measurable_const.prodMk measurable_snd)) measurable_const measurable_snd)).sub
        (measurable_line (hp.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const measurable_fst)
    intro z hz
    dsimp only
    rw [hQ _ _ R.ha hz.2,hP _ _ hz.1 hz.2]
    rfl
  refine ⟨fun z => R.h - (∫ t in R.a..z.1, P (t,R.d)) - (∫ t in R.d..z.2, Q (z.1,t)),?_,?_⟩
  · exact (measurable_const.sub (measurable_line
      (hp.comp (measurable_snd.prodMk measurable_const)) measurable_const measurable_fst)).sub
      (measurable_line (hq.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const measurable_snd)
  intro z hz
  dsimp only
  rw [hP _ _ hz.1 R.hd,hQ _ _ hz.1 hz.2]
  rfl

end Flows.Anosov.Transverse
