module

public import Flows.Anosov.RelativeMotion.RelativeCorners

/-! # Additivity of mixed differences -/

@[expose] public section
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {a b c d : ℝ} {R : Set (ℝ × ℝ)}
    {I : Finset (Set (ℝ × ℝ))}

/-- Disjoint indicator sum.
Count each point in the union exactly once. -/
theorem mark_union (h : (I : Set (Set (ℝ × ℝ))).PairwiseDisjoint id) (p : ℝ × ℝ) :
    mark (⋃₀ ↑I) p = ∑ R ∈ I, mark R p := by
  classical
  by_cases hp : p ∈ ⋃₀ (I : Set (Set (ℝ × ℝ)))
  · obtain ⟨R,hR,hr⟩ := mem_sUnion.mp hp
    rw [Finset.sum_eq_single_of_mem R hR]
    · simp [mark,hp,hr]
    intro S hS hs
    have hu : p ∉ S := fun hv => disjoint_left.mp (h hS hR hs) hv hr
    simp [mark,hu]
  rw [Finset.sum_eq_zero]
  · simp [mark,hp]
  intro R hR
  have hu : p ∉ R := fun hv => hp (mem_sUnion.mpr ⟨R,hR,hv⟩)
  simp [mark,hu]

/-- Stabilization.
Use a sufficiently small positive step. -/
theorem corner_limit (hR : R ∈ cells) (p : ℝ × ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), mixedIndicator R p h = corner R p := by
  obtain ⟨_,⟨a,b,hab,rfl⟩,_,⟨c,d,hcd,rfl⟩,rfl⟩ := hR
  have hh := corner_eventually hab hcd p
  have ht := tendsto_const_nhds.congr' (EventuallyEq.symm hh)
  rw [corner,ht.limUnder_eq]
  exact hh

/-- Additivity of corner coefficients.
Choose the step simultaneously for finitely many cells. -/
theorem corner_union (hi : (I : Set (Set (ℝ × ℝ))) ⊆ cells)
    (h : (I : Set (Set (ℝ × ℝ))).PairwiseDisjoint id)
    (hu : ⋃₀ (I : Set (Set (ℝ × ℝ))) ∈ cells) (p : ℝ × ℝ) :
    corner (⋃₀ ↑I) p = ∑ R ∈ I, corner R p := by
  have hs := (eventually_all_finite I.finite_toSet).mpr
    (fun R hR => corner_limit (hi hR) p)
  obtain ⟨t,ht,hj⟩ := ((corner_limit hu p).and hs).exists
  rw [← ht,← Finset.sum_congr rfl (fun R hR => hj R hR)]
  simp only [mixedIndicator,mark_union h,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- Four corners.
Sum the function against the signed coefficients. -/
theorem corner_sum (F : ℝ × ℝ → ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    HasSum (fun p => F p * corner (Ioc a b ×ˢ Ioc c d) p)
      (F (b,d) - F (a,d) - (F (b,c) - F (a,c))) := by
  have hs (x y : ℝ) : HasSum (fun p : ℝ × ℝ =>
      F p * (if p.1 = x then 1 else 0) * (if p.2 = y then 1 else 0)) (F (x,y)) := by
    convert hasSum_ite_eq (x,y) (F (x,y)) using 1
    funext ⟨u,v⟩
    by_cases hu : u = x <;> by_cases hv : v = y <;> simp [hu,hv]
  convert ((hs b d).sub (hs a d)).sub ((hs b c).sub (hs a c)) using 1
  funext p
  obtain ⟨t,h₁,h₂⟩ := ((corner_limit (R := Ioc a b ×ˢ Ioc c d)
    ⟨_,⟨_,_,hab,rfl⟩,_,⟨_,_,hcd,rfl⟩,rfl⟩ p).and (corner_eventually hab hcd p)).exists
  rw [← h₁,h₂]
  ring

end Flows.Anosov.Relative
