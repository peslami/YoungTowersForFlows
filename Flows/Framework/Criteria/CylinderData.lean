module

public import Flows.Framework.Criteria.CylinderSum
public import Flows.Framework.Criteria.WordComparison
public import Flows.Framework.Criteria.ProjectedMeasures

/-! # Comparable displacement and cylinder diameters -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}
variable {d : X → X → ℝ} {C c η K : ℝ} {m : Measure Y}

/-- For Proposition 4.3. Cylinders with comparable displacement.
The auxiliary distance need not define the given Borel structure.
Specify the diameters by their least upper bound property.
The tail is stated at positive radii up to one. -/
structure Comparable (T : YoungStructure ψ X Y ι) (m : Measure Y) (d : X → X → ℝ)
    (width : List ι → ℝ) (lam κ η C c : ℝ) : Prop where
  unit : width [] = 1
  separates : ∀ x z, x ≠ z → 0 < d x z
  zero : ∀ x, d x x = 0
  diameter : ∀ w, IsLUB {a | ∃ x z, d (T.B.back w x) (T.B.back w z) = a} (width w)
  shrink : ∀ i w, width (i :: w) ≤ lam * width w
  lower : 0 < lam
  upper : lam < 1
  exponent : 0 < κ
  holder : 0 < η
  constant : 0 < C
  positive : 0 < c
  expand : ∀ w x z, c * width w * d x z ≤ d (T.B.back w x) (T.B.back w z)
  tail : ∀ s : ℝ, 0 < s → s ≤ 1 →
    T.ν (⋃ i, ⋃ (_ : width [i] < s), T.A i) ≤ ENNReal.ofReal (C*s^κ)
  size : ∀ x z y v, |displacement T.B.shift x z y v| ≤ C*d x z*dist y v^η
  large : ∀ x z, ENNReal.ofReal c ≤
    (m.prod m) {p | c*d x z ≤ |displacement T.B.shift x z p.1 p.2|}

namespace Comparable
variable (h : Comparable T m d width lam κ η C c)
include h

/-- A separated pair.
Use the unit diameter in the auxiliary distance. -/
theorem pair : ∃ x z, 1/2 < d x z := by
  have hl := h.diameter []
  rw [h.unit] at hl
  obtain ⟨a,⟨x,z,rfl⟩,ha⟩ := hl.exists_between (show (1:ℝ)/2 < 1 by norm_num)
  exact ⟨x,z,ha.1⟩

/-- Positive diameters.
The lower distortion inequality prevents collapse to a point. -/
theorem sizes : Sizes width lam := by
  refine ⟨h.unit,?_,h.lower,h.upper,h.shrink⟩
  intro w
  obtain ⟨x,z,hz⟩ := h.pair
  have hn : T.B.back w x ≠ T.B.back w z := by
    intro he
    have hx := (T.strips.word_right w x).symm.trans
      ((congrArg (T.F^[w.length]) he).trans (T.strips.word_right w z))
    rw [hx,h.zero] at hz
    norm_num at hz
  exact (h.separates _ _ hn).trans_le ((h.diameter w).1 ⟨x,z,rfl⟩)

/-- Child diameter.
Apply distortion to the parent word and take the least
upper bound over the one-symbol image. -/
theorem child (w : List ι) (i : ι) :
    c * width w * width [i] ≤ width (i :: w) := by
  have hp := mul_pos h.positive (h.sizes.positive w)
  rw [← le_div_iff₀' hp]
  apply (h.diameter [i]).2
  rintro _ ⟨x,z,rfl⟩
  rw [le_div_iff₀' hp]
  exact (h.expand w _ _).trans ((h.diameter (i::w)).1 ⟨x,z,rfl⟩)

end Comparable

end Cylinders
end
end Flows.Framework
