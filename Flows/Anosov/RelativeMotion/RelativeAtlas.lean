module

public import Flows.Anosov.RelativeMotion.RelativeLocal

/-! # Uniform stable coefficient estimates -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U V : Box A} {η m H K : ℝ}

/-- Coefficient comparison.
Control the stable derivative on connected families of transitions. -/
def Comparison (η m K : ℝ) (U V : Box A) : Prop :=
  (∀ z ∈ U.overlap V, m ≤ |change U V z|) ∧
    ∀ (J : Set ℝ) (Z : ℝ → Coordinates) (d : ℝ), 0 ≤ d →
      OrdConnected J → MapsTo Z J (U.overlap V) → ContinuousOn (change U V ∘ Z) J →
      (∀ x ∈ J, ∀ y ∈ J, dist (Z x).1.2 (Z y).1.2 ≤ d) →
      ∀ x ∈ J, ∀ y ∈ J, |change U V (Z x)-change U V (Z y)| ≤ K * d^η

/-- Common comparison constant.
Choose one coefficient bound over the finite atlas. -/
theorem comparison (s : Finset (Box A)) (hn : s.Nonempty)
    (hH : 0 ≤ H) (he : 0 < η)
    (h : ∀ U ∈ s, ∀ V ∈ s, Estimate η m H U V false) :
    ∃ K ≥ 0, ∀ U ∈ s, ∀ V ∈ s, Comparison η m K U V := by
  classical
  let I := s × s
  choose L hL hl using fun i : I =>
    change_bound (h _ i.1.property _ i.2.property) hH he
  obtain ⟨B,hB⟩ := hn
  have ht : (Finset.univ : Finset I).Nonempty := ⟨(⟨B,hB⟩,⟨B,hB⟩),Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ L ht
  refine ⟨L k,hL k,?_⟩
  intro U hu V hv
  let i : I := (⟨U,hu⟩,⟨V,hv⟩)
  refine ⟨fun z hz => (h U hu V hv z hz).1,?_⟩
  intro J Z d hd ho hm hc hh x hx y hy
  exact (hl i J Z d hd ho hm hc hh x hx y hy).trans
    (mul_le_mul_of_nonneg_right (hk i (Finset.mem_univ _)) (by positivity))

end Flows.Anosov.Relative
