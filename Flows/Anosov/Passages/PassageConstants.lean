module

public import Flows.Anosov.Passages.PassageEstimate

/-! # Common one-step constants -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {η : ℝ}

/-- Constants for both axes.
Take extrema over the finite family of ordered overlaps and axis choices. -/
theorem constants_flight (he : 0 < η) (he' : η ≤ 1)
    (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ W ∈ s, ∀ p ∈ W.outerBox, ChartRegular η W.b p) :
    ∃ m H : ℝ, 0 < m ∧ 0 ≤ H ∧ ∀ U ∈ s, ∀ W ∈ s, ∀ a, Estimate η m H U W a := by
  classical
  let I := s × s × Bool
  choose m H hm hH hb using fun i : I =>
    estimate_flight he he' i.1 i.2.1 (hc _ i.1.property) (hc _ i.2.1.property) i.2.2
  obtain ⟨B,hB⟩ := hn
  have ht : (Finset.univ : Finset I).Nonempty :=
    ⟨(⟨B,hB⟩,⟨B,hB⟩,true),Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ m ht
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ H ht
  refine ⟨m j,H k,hm j,hH k,?_⟩
  intro U hu W hw a z hz
  let i : I := (⟨U,hu⟩,⟨W,hw⟩,a)
  obtain ⟨hl,hr⟩ := hb i z hz
  refine ⟨(hj i (Finset.mem_univ _)).trans hl,?_⟩
  intro w hw' y hy
  exact (hr w hw' y hy).trans
    (mul_le_mul_of_nonneg_right (hk i (Finset.mem_univ _)) (by positivity))

end Flows.Anosov.Passage
