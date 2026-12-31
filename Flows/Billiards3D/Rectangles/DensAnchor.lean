import Flows.Billiards3D.Exchange.Normalize

/-! # DensAnchor -/

open MeasureTheory Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable K]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}

/-- Prefixes of finite itineraries. Equality at
one depth implies equality at every smaller depth. -/
structure Prefix (X K : Type) [MeasurableSpace X] where
  key : ℕ → X → K
  cell : ∀ n k, MeasurableSet {x | key n x = k}
  shorter : ∀ {n m : ℕ} {x u}, n ≤ m → key m x = key m u → key n x = key n u

namespace Prefix
variable (P : Prefix X K)

/-- A bound at a fixed first coordinate. The comparison is imposed separately at each depth. -/
def SectionBound (μ : Measure X) (ν : Measure Y) (H : X × Y → ℝ) (r : ℕ → ℝ) (x : X) :=
  ∀ n : ℕ, ∀ᵐ u ∂μ, P.key n x = P.key n u →
    ∀ᵐ y ∂ν, |H (x,y)-H (u,y)| ≤ r n

omit [Countable K] in
/-- Pick one point of a full-measure set in each cell
of positive mass. -/
theorem select {G : X → Prop} (hm : μ univ = 1) (hg : ∀ᵐ x ∂μ, G x) :
    ∃ a : ℕ → K → X, (∀ n k, G (a n k)) ∧
      ∀ n k, μ {x | P.key n x = k} ≠ 0 → P.key n (a n k) = k := by
  have pick (s : Set X) (hs : μ s ≠ 0) : ∃ x ∈ s, G x := by
    by_contra! h
    exact hs (measure_mono_null (show s ⊆ {x | ¬ G x} from h) (ae_iff.mp hg))
  obtain ⟨x,_,hx⟩ := pick univ (by rw [hm]; exact one_ne_zero)
  have aux (n : ℕ) (k : K) :
      ∃ u, G u ∧ (μ {x | P.key n x = k} ≠ 0 → P.key n u = k) := by
    by_cases he : μ {x | P.key n x = k} = 0
    · exact ⟨x,hx,fun h => (h he).elim⟩
    obtain ⟨u,hu,hg'⟩ := pick _ he
    exact ⟨u,hg',fun _ => hu⟩
  choose a h₁ h₂ using aux
  exact ⟨a,h₁,h₂⟩

/-- Almost every future belongs only to cells of
positive mass. Countability is used at each fixed depth. -/
theorem positive_ae (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ n, μ {u | P.key n u = P.key n x} ≠ 0 := by
  have h (n : ℕ) (k : K) :
      ∀ᵐ x ∂μ, P.key n x = k → μ {u | P.key n u = k} ≠ 0 := by
    by_cases he : μ {u | P.key n u = k} = 0
    · exact (ae_iff.mpr (by simpa only [ne_eq,not_not] using he) : ∀ᵐ x ∂μ, P.key n x ≠ k).mono fun _ hx hk => (hx hk).elim
    exact Eventually.of_forall fun _ _ => he
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (h n))] with x hx n
  exact hx n _ rfl

/-- At a zero-mass prefix retain the point of the last
positive prefix. At depth zero use a common reference point. -/
def chosen (μ : Measure X) (a : ℕ → K → X) (x₀ x : X) : ℕ → X
  | 0 => x₀
  | n+1 => if μ {u | P.key n u = P.key n x} = 0 then chosen μ a x₀ x n else a n (P.key n x)

end Prefix
end Flows.Billiards3D.Section.Density
