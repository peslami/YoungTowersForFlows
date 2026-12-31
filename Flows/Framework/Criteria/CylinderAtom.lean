module

public import Flows.Framework.Criteria.CylinderData
public import Flows.Framework.Criteria.CylinderEndpoints

/-! # A pair measure inside a fixed subcylinder -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Cylinders
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {d : X → X → ℝ} {width : List ι → ℝ} {r η C c K lam L κ a : ℝ} {m : Measure Y}

/-- Pair measure on a subcylinder.
The parent word w determines the scale factor and the anchors.
Both marginals are estimated on the smaller cylinder of v. -/
structure Atom (T : YoungStructure ψ X Y ι) (m : Measure Y) (width : List ι → ℝ)
    (r η C c K : ℝ) (w v : List ι) (τ : Measure (Triple X)) : Prop where
  mass : τ univ = 1
  factor : ∀ᵐ p ∂τ, (p.2.2 : ℝ) = width w / r
  first : ∀ A : Set X, MeasurableSet A →
    T.ν (wordStrip T.F T.A v) * τ {p | p.1 ∈ A} ≤
      ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A v)
  second : ∀ A : Set X, MeasurableSet A →
    T.ν (wordStrip T.F T.A v) * τ {p | p.2.1 ∈ A} ≤
      ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A v)
  lower : ENNReal.ofReal c ≤
    (τ.prod (m.prod m)) {p | c * r ≤
      |displacement T.B.shift p.1.1 p.1.2.1 p.2.1 p.2.2|}
  size : ∀ z ∈ wordStrip T.F T.A w, ∀ᵐ p ∂τ, ∀ y v : Y,
    |displacement T.B.shift z p.1 y v| ≤ C * r * (p.2.2 : ℝ) * dist y v ^ η ∧
    |displacement T.B.shift p.1 p.2.1 y v| ≤ C * r * dist y v ^ η

/-- Two inverse images. Apply the same
inverse word to the two future coordinates. -/
def paired (T : YoungStructure ψ X Y ι) (v : List ι) (b : Ici (1 : ℝ)) (p : X × X) :
    Triple X := (T.B.back v p.1,T.B.back v p.2,b)

/-- Measurability of the pair map. The auxiliary
distance does not enter this map. -/
theorem paired_measurable (T : YoungStructure ψ X Y ι) (v : List ι) (b : Ici (1 : ℝ)) :
    Measurable (paired T v b) :=
  ((T.strips.back_measurable v).comp measurable_fst).prodMk
    (((T.strips.back_measurable v).comp measurable_snd).prodMk measurable_const)

namespace Comparable
variable (h : Comparable T m d width lam κ η C c)
include h

/-- Diameter on the cylinder. Each of the two
points has an inverse-word representation. -/
theorem cylinder_distance (v : List ι) {x z : X} (hx : x ∈ wordStrip T.F T.A v)
    (hz : z ∈ wordStrip T.F T.A v) : d x z ≤ width v := by
  rw [T.strips.word_range] at hx hz
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := hz
  exact (h.diameter v).1 ⟨x,z,rfl⟩

/-- Lower bound from separated futures.
Restrict the outer integral to the measurable set S of separated
pairs. The stable coordinates are then integrated against m × m. -/
theorem atom_lower (hm : m univ = 1) {S : Set (X × X)} (hS : MeasurableSet S)
    (ha : 0 < a) (hd : ∀ p ∈ S, a ≤ d p.1 p.2)
    (hr : 0 < r) {v : List ι} (hv : r ≤ width v) (b : Ici (1 : ℝ))
    {c' : ℝ} (hc : c' ≤ c*c*a) (hc' : c' ≤ c * ((T.ν.prod T.ν) S).toReal) :
    ENNReal.ofReal c' ≤
      (((T.ν.prod T.ν).map (paired T v b)).prod (m.prod m))
        {p | c' * r ≤ |displacement T.B.shift p.1.1 p.1.2.1 p.2.1 p.2.2|} := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have hf := paired_measurable T v b
  have he := Measure.map_prod_map (T.ν.prod T.ν) (m.prod m) hf measurable_id
  rw [Measure.map_id] at he
  have htest := measurable_displacement_test T.shift (c'*r)
  have hmap := hf.prodMap (measurable_id (α := Y × Y))
  rw [he,Measure.map_apply hmap htest,Measure.prod_apply (hmap htest)]
  refine (ENNReal.ofReal_le_ofReal hc').trans ?_
  rw [ENNReal.ofReal_mul h.positive.le,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← setLIntegral_const,← lintegral_indicator hS]
  apply lintegral_mono
  intro p
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    refine (h.large (T.B.back v p.1) (T.B.back v p.2)).trans (measure_mono ?_)
    intro q hq
    refine le_trans ?_ (show c*d (T.B.back v p.1) (T.B.back v p.2) ≤
      |displacement T.B.shift _ _ q.1 q.2| from hq)
    calc
      _ ≤ c*c*a*r := mul_le_mul_of_nonneg_right hc hr.le
      _ = c*(c*r*a) := by ring
      _ ≤ c*(c*width v*d p.1 p.2) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hv h.positive.le) (hd p hp) ha.le
          (mul_nonneg h.positive.le (hr.le.trans hv))) h.positive.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.expand v _ _) h.positive.le
  · rw [indicator_of_notMem hp]
    exact bot_le

end Comparable
end
end Flows.Framework.Cylinders
