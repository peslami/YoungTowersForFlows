module

public import Flows.Framework.Criteria.SymbolicMetric

/-! # The separation metric of an itinerary

Use a prescribed rate for the distance between distinct futures.
The open sets are exactly those induced by the sequence of labels,
including when the set of itineraries is not closed.
-/

@[expose] public section
open Set Filter Function Topology PiNat
namespace Flows.Framework
variable {X ι : Type*} {a : X → ℕ → ι} {r : ℝ}
open scoped Classical

/-- Separation distance. Distinct points with
the same itinerary are excluded by injectivity in the metric construction. -/
noncomputable def separation (a : X → ℕ → ι) (r : ℝ) (x y : X) : ℝ :=
  if a x = a y then 0 else r ^ firstDiff (a x) (a y)

namespace separation

/-- Symmetry. The first differing index does
not depend on the order of the sequences. -/
theorem symm (a : X → ℕ → ι) (r : ℝ) (x y : X) :
    separation a r x y = separation a r y x := by
  rw [separation,separation,firstDiff_comm,eq_comm (a := a x)]

/-- Triangle inequality. Agreement of consecutive
pairs through the same prefix implies agreement of the endpoints. -/
theorem triangle (hr : 0 < r) (hs : r < 1) (a : X → ℕ → ι) (x y z : X) :
    separation a r x z ≤ separation a r x y + separation a r y z := by
  unfold separation
  by_cases h : a x = a z
  · rw [ite_eq_left h]
    split_ifs <;> positivity
  by_cases hx : a x = a y
  · simp [hx]
  by_cases hy : a y = a z
  · simp [hy]
  rw [ite_eq_right h,ite_eq_right hx,ite_eq_right hy]
  refine (pow_le_pow_of_le_one hr.le hs.le (min_firstDiff_le _ (a y) _ h)).trans ?_
  rcases min_choice (firstDiff (a x) (a y)) (firstDiff (a y) (a z)) with e | e
  · rw [e]; exact le_add_of_nonneg_right (by positivity)
  · rw [e]; exact le_add_of_nonneg_left (by positivity)

/-- Cylinder diameter. Agreement on the first
`n` labels bounds the separation distance by the corresponding power. -/
theorem le_pow (hr : 0 < r) (hs : r < 1) {x y : X} {n : ℕ}
    (h : a x ∈ cylinder (a y) n) : separation a r x y ≤ r ^ n := by
  unfold separation
  split_ifs with he
  · positivity
  · exact pow_le_pow_of_le_one hr.le hs.le ((mem_cylinder_iff_le_firstDiff he n).mp h)

/-- Small distance. A strict power bound implies
agreement through the given prefix. -/
theorem cylinder_of_lt (hr : 0 < r) (hs : r < 1) {x y : X} {n : ℕ}
    (h : separation a r x y < r ^ n) : a x ∈ cylinder (a y) n := by
  by_cases he : a x = a y
  · rw [he]; exact self_mem_cylinder _ _
  rw [separation,ite_eq_right he] at h
  apply (mem_cylinder_iff_le_firstDiff he n).mpr
  exact le_of_not_gt fun hn => h.not_ge (pow_le_pow_of_le_one hr.le hs.le hn.le)

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- Itinerary metric. The topology is the
one induced by the coordinate map into the product of discrete spaces. -/
@[instance_reducible] noncomputable def metric (hi : Injective a) (hr : 0 < r) (hs : r < 1) : MetricSpace X := by
  let _ : TopologicalSpace X := TopologicalSpace.induced a inferInstance
  refine MetricSpace.ofDistTopology (separation a r) (fun x => by simp [separation])
    (symm a r) (triangle hr hs a) ?_ ?_
  · intro s
    rw [isOpen_iff_mem_nhds]
    simp only [nhds_induced,mem_comap]
    constructor
    · intro h x hx
      obtain ⟨t,ht,hts⟩ := h x hx
      obtain ⟨_,⟨v,n,rfl⟩,hv,hsub⟩ :=
        (isTopologicalBasis_cylinders (fun _ => ι)).mem_nhds_iff.mp ht
      refine ⟨r ^ n,pow_pos hr _,fun y hy => hts (hsub ?_)⟩
      rw [← mem_cylinder_iff_eq.mp hv]
      exact cylinder_of_lt hr hs ((symm a r x y) ▸ hy)
    · intro h x hx
      obtain ⟨ε,hε,he⟩ := h x hx
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hs
      refine ⟨cylinder (a x) n,(isOpen_cylinder _ _ _).mem_nhds (self_mem_cylinder _ _),?_⟩
      intro y hy
      apply he
      rw [symm]
      exact (le_pow hr hs hy).trans_lt hn
  · intro x y h
    by_contra hn
    rw [separation,ite_eq_right (hi.ne hn)] at h
    exact (pow_pos hr _).ne' h

end separation
end Flows.Framework
