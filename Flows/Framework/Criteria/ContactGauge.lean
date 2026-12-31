module

public import Flows.Framework.Mixing.Main
public import Flows.Framework.Towers.IterateMeasure

/-! # Displacement controlled by distances on unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}

/-- Nearby points in different boxes.
The second point has the same past as the first. -/
def edge (S : Set (Set X × Set Y)) (d : X → X → Y → ℝ) (b β r : ℝ) :=
  {p : X × Y | ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ p ∈ P.1 ×ˢ P.2 ∧
    ∃ z, (z,p.2) ∈ Q.1 ×ˢ Q.2 ∧ d p.1 z p.2 ≤ r^(1-2*β)/b}

/-- Distance gauge.
The exceptional set includes the uncovered points and
the points near another box on the same unstable plaque. -/
def data (S : Set (Set X × Set Y)) (d : X → X → Y → ℝ) (b β r : ℝ) : Data X Y where
  boxes := S
  gauge x z y := ENNReal.ofReal (b*d x z y + r^(1+2*β))
  bad := (⋃ P ∈ S, P.1 ×ˢ P.2)ᶜ ∪ edge S d b β r

/-- Local distance estimates.
The coefficient multiplying the distance and the boxes
may depend on the outer radius. -/
structure Layout (s : X → Y → ℝ) (ν : Measure X) (m : Measure Y)
    (d : X → X → Y → ℝ) (C α β r b : ℝ) (S : Set (Set X × Set Y)) : Prop where
  positive : 0 < b
  countable : S.Countable
  measurable : ∀ P ∈ S, MeasurableSet P.1 ∧ MeasurableSet P.2
  mass : ∀ P ∈ S, 0 < ν P.1 ∧ 0 < m P.2
  disjoint : S.PairwiseDisjoint (fun P => P.1 ×ˢ P.2)
  uncovered : (ν.prod m) (⋃ P ∈ S, P.1 ×ˢ P.2)ᶜ ≤ ENNReal.ofReal (C*r^α)
  boundary : (ν.prod m) (edge S d b β r) ≤ ENNReal.ofReal (C*r^α)
  compare : ∀ P ∈ S, ∀ x ∈ P.1, ∀ z ∈ P.1, ∀ y ∈ P.2, ∀ v ∈ P.2,
    d x z v ≤ C * (d x z y + r^(1+2*β)/b)
  bound : ∀ P ∈ S, ∀ x ∈ P.1, ∀ z ∈ P.1, ∀ y ∈ P.2, ∀ v ∈ P.2,
    |displacement s x z y v| ≤ C * (b*d x z y + r^(1+2*β))

/-- Geometry with unit weights.
The two exceptional sets together cost at most twice
the original bound. -/
theorem Layout.geometry (h : Layout B.shift ν m d C α β r b S)
    (hm : Measurable fun q : X × X × Y => d q.1 q.2.1 q.2.2)
    (hC : 1 ≤ C) (hr : 0 < r) (F : X → X) (hν : ν univ = 1) :
    Geometry ν m univ (Visits.fullFamily F hν).densities (2*C) α r (data S d b β r) := by
  have he : ENNReal.ofReal (C*r^α) + ENNReal.ofReal (C*r^α) =
      ENNReal.ofReal (2*C*r^α) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul,add_mul]
  refine ⟨h.countable,h.measurable,h.mass,h.disjoint,
    ((measurable_const.mul hm).add measurable_const).ennreal_ofReal,?_,?_⟩
  · rintro _ ⟨ε,rfl⟩
    simp only [Visits.fullFamily,ENNReal.ofReal_one,
      univ_prod_univ,Data.covered,data]
    rw [show ν.withDensity (fun _ => 1) = ν from withDensity_one,← compl_eq_univ_sdiff]
    exact h.uncovered.trans ((le_add_self).trans_eq he)
  rintro _ ⟨ε,rfl⟩
  simp only [Visits.fullFamily,ENNReal.ofReal_one,data]
  rw [show ν.withDensity (fun _ => 1) = ν from withDensity_one]
  exact (measure_union_le _ _).trans ((add_le_add h.uncovered h.boundary).trans_eq he)

/-- Distance contraction with an additive term.
For each branch allow a change of the past in the terminal
box. In both cases the additive term is paid only once. -/
theorem gauge_step {u v e t : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 < b)
    (hv : 0 ≤ v) (ht : 2*t*C ≤ 1)
    (hu : u ≤ t * (C * (v + e/b))) :
    ENNReal.ofReal (b*u+e) ≤ ENNReal.ofReal (1/2)*ENNReal.ofReal (b*v+e) +
      ENNReal.ofReal (2*C*e) := by
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hx := mul_le_mul_of_nonneg_left hu hb.le
  rw [show b*(t*(C*(v+e/b))) = t*C*(b*v+e) by field_simp] at hx
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ b*v+e by positivity),
    mul_le_mul_of_nonneg_right hC he]

/-- The three coherence bounds.
For the separation clause only points covered by different
boxes require the boundary estimate. -/
theorem Layout.pair (h : Layout B.shift ν m d C α β r b S) (hC : 1 ≤ C) (hr : 0 < r)
    (hd : ∀ x z y, 0 ≤ d x z y) {t : ℝ} (ht : 2*t*C ≤ 1) (ht' : 0 ≤ t)
    (hc : ∀ i x z y, d (B.inverse i x) (B.inverse i z) y ≤ t*d x z (B.stable i y))
    (x z : X) : Pair B m (data S d b β r) (2*C) (1/2) β r x z := by
  have hb := h.positive
  constructor
  · intro P hP hx hz
    refine ae_of_all _ fun y hy => ae_of_all _ fun v hv => ?_
    rw [magnitude,data,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((h.bound P hP x hx z hz y hy v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (mul_nonneg hb.le (hd _ _ _))
        (by positivity))))
  · intro i
    refine ae_of_all _ fun y => gauge_step hC (by positivity) hb (hd _ _ _) ht
      ((hc i x z y).trans (mul_le_mul_of_nonneg_left ?_ ht'))
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (add_nonneg (hd _ _ _) (by positivity)) hC)
  · intro i P hP hx hz
    exact ae_of_all _ fun y hy => ae_of_all _ fun v hv =>
      gauge_step hC (by positivity) hb (hd _ _ _) ht
        ((hc i x z y).trans (mul_le_mul_of_nonneg_left (h.compare P hP x hx z hz v hv _ hy) ht'))
  refine ae_of_all _ fun y hy => ?_
  by_cases hx : (x,y) ∈ (data S d b β r).covered
  · by_cases hz : (z,y) ∈ (data S d b β r).covered
    · obtain ⟨P,hP,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨Q,hQ,hz⟩ := mem_iUnion₂.mp hz
      by_cases he : P = Q
      · exact Or.inl ⟨P,hP,hx,he.symm ▸ hz⟩
      have hu : b*d x z y + r^(1+2*β) ≤ r^(1-2*β) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hy
      refine Or.inr (Or.inr (Or.inl (Or.inr ⟨P,hP,Q,hQ,he,hx,z,hz,?_⟩)))
      rw [le_div_iff₀' hb]
      exact (le_add_of_nonneg_right (by positivity)).trans hu
    exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
  exact Or.inr (Or.inr (Or.inl (Or.inl hx)))

end
end Flows.Framework.Contact
