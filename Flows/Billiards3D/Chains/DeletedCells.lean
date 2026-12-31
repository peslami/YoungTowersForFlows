import Flows.Billiards3D.Chains.Patch
/-! # Counting deleted cells and transferring their cost -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : X → X → Prop} {A B S : Set X} {a b : X}

variable [Fintype ι] [DecidableEq ι] {Q : ι → Set X} {ε M L U : ℝ}

omit [DecidableEq ι] in
theorem count_cost (hQ : ∀ i, MeasurableSet (Q i))
    (hM : BoundedOverlap Finset.univ Q M) (hl : ∀ i, L ≤ μ.real (Q i))
    (D : Finset ι) :
    D.card * L ≤ μ.real (⋃ i ∈ D, Q i) * M := by
  let E := ⋃ i ∈ D, Q i
  have hm : MeasurableSet E := (D.finite_toSet).measurableSet_biUnion fun i _ => hQ i
  let f := fun i => (Q i).indicator (fun _ => (1:ℝ))
  have hf (i) (_ : i ∈ D) : Integrable (f i) μ := (integrable_const _).indicator (hQ i)
  have hp : (fun x => ∑ i ∈ D, f i x) ≤ E.indicator (fun _ => M) := by
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => f i x) (Finset.subset_univ D)
        (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)).trans (hM x)
    rw [indicator_of_notMem hx]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => indicator_of_notMem
      (fun he : x ∈ Q i => hx (mem_iUnion₂.mpr ⟨i,hi,he⟩)) _)
  have ht := integral_mono (integrable_finsetSum D hf) ((integrable_const _).indicator hm) hp
  rw [integral_finsetSum D hf,integral_indicator_const M hm,smul_eq_mul] at ht
  refine le_trans ?_ ht
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  unfold f
  rw [integral_indicator_const 1 (hQ i),smul_eq_mul,mul_one]
  exact hl i

theorem patch_cost
    (hc : S ⊆ ⋃ i, Q i) (hu : ∀ i, μ.real (Q i) ≤ U)
    {G : Finset ι} (h : ∀ i ∈ G, ∀ᵐ x ∂μ, x ∈ Q i \ B → R a x) :
    μ.real (S \ {x | R a x}) ≤ μ.real B + (Gᶜ).card * U := by
  classical
  have ha := ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))
  have hh : ∀ᵐ x ∂μ, x ∈ S \ (B ∪ ⋃ i ∈ Gᶜ, Q i) → R a x := by
    filter_upwards [ha] with x hx hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx'.1)
    have hi' : i ∈ G := by
      by_contra hn
      exact hx'.2 (Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr hn,hi⟩))
    exact hx i hi' ⟨hi,fun hb => hx'.2 (Or.inl hb)⟩
  have hs : S \ {x | R a x} ⊆ (B ∪ ⋃ i ∈ Gᶜ, Q i) ∪
      ((S \ (B ∪ ⋃ i ∈ Gᶜ, Q i)) \ {x | R a x}) := by grind
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [miss hh,add_zero]
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_biUnion_finset_le _ _).trans ?_))
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul Gᶜ (fun i => μ.real (Q i)) U (fun i _ => hu i)

end Patch
end Flows.Billiards3D.Section.Polygon
end
