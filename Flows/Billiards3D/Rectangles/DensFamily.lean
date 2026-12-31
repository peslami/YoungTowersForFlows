import Flows.Billiards3D.Rectangles.DensPair

/-! # DensFamily -/

open MeasureTheory Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K}

/-- The common set of pasts and the countable
family of future representatives. -/
structure Family (P : Prefix X K) (μ : Measure X) (ν : Measure Y)
    (H : X × Y → ℝ) (r : ℕ → ℝ) where
  a : ℕ → K → X
  x₀ : X
  valid : ∀ n k, μ {u | P.key n u = k} ≠ 0 → P.key n (a n k) = k
  good : ∀ x ∈ pool a x₀, P.SectionBound μ ν H r x
  pasts : Set Y
  borel : MeasurableSet pasts
  full : ∀ᵐ y ∂ν, y ∈ pasts
  bound : ∀ y ∈ pasts, ∀ x ∈ pool a x₀, ∀ u ∈ pool a x₀, ∀ n, P.key n x = P.key n u →
    P.live μ x n → |H (x,y)-H (u,y)| ≤ 2*r n

/-- Select the family using only the comparison for
almost every pair under the product of the first marginal with itself. -/
theorem family [Countable K] (hm : μ univ = 1)
    (h : ∀ᵐ x ∂μ, P.SectionBound μ ν H r x) :
    Nonempty (P.Family μ ν H r) := by
  obtain ⟨a,ha,hv⟩ := P.select hm h
  obtain ⟨x,hx⟩ : ∃ x, P.SectionBound μ ν H r x := by
    by_contra! hn
    have hu := measure_mono_null (show univ ⊆ {x | ¬ P.SectionBound μ ν H r x} from
      fun x _ => hn x) (ae_iff.mp h)
    exact one_ne_zero (hm.symm.trans hu)
  have hc : (pool a x).Countable := (countable_range _).insert _
  have hg : ∀ u ∈ pool a x, P.SectionBound μ ν H r u := by
    rintro _ (rfl|⟨⟨n,k⟩,rfl⟩)
    · exact hx
    exact ha n k
  let E := {y | ¬ ∀ u ∈ pool a x, ∀ v ∈ pool a x, ∀ n, P.key n u = P.key n v →
    P.live μ u n → |H (u,y)-H (v,y)| ≤ 2*r n}
  have he : ν E = 0 := ae_iff.mp (simultaneous hc hg)
  refine ⟨⟨a,x,hv,hg,(toMeasurable ν E)ᶜ,(measurableSet_toMeasurable _ _).compl,
    ?_,fun y hy => ?_⟩⟩
  · rw [ae_iff]
    simp only [mem_compl_iff,not_not]
    change ν (toMeasurable ν E) = 0
    rwa [measure_toMeasurable]
  exact not_not.mp fun h' => hy (subset_toMeasurable ν E (show y ∈ E from h'))

end Flows.Billiards3D.Section.Density.Prefix
