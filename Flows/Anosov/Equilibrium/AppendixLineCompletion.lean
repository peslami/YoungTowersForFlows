module

public import Flows.Anosov.Equilibrium.AppendixLineExtension

/-! # Complete arclength lines extending local unstable arcs -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {x y r : ℝ}

/-- Extension to the entire real line.
The sequence becomes constant on a neighborhood of each parameter. -/
theorem UnitIntervals.complete (h : A.UnitIntervals r) (hr : 0 < r) (hxy : x ≤ y)
    (hg : ∀ t ∈ Icc x y, A.UnitAt γ t) :
    ∃ σ : ℝ → M, EqOn σ γ (Icc x y) ∧ A.RegularCurve σ ∧ ∀ z, A.arcSpeed σ z = 1 := by
  obtain ⟨u,h₀,hu,he⟩ := h.sequence hr hxy hg
  have hi (z : ℝ) : ∃ n : ℕ, x-n*r < z ∧ z < y+n*r := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max (x-z) (z-y)/r)
    obtain ⟨hl,hr'⟩ := max_lt_iff.mp ((div_lt_iff₀ hr).mp hn)
    exact ⟨n,by linarith,by linarith⟩
  choose N hn using hi
  let σ := fun z => u (N z) z
  have hh (n : ℕ) (z) (hz : z ∈ Icc (x-n*r) (y+n*r)) : σ z = u n z := by
    rcases le_total n (N z) with h'|h'
    · exact he _ _ h' hz
    exact (he _ _ h' ⟨(hn z).1.le,(hn z).2.le⟩).symm
  have hk (z : ℝ) : A.UnitAt σ z := by
    obtain ⟨hl,hr'⟩ := hn z
    exact (hu _ z ⟨hl.le,hr'.le⟩).congr
      (eventuallyEq_of_mem (Icc_mem_nhds hl hr') (hh _))
  refine ⟨σ,?_,?_,fun z => (hk z).unit⟩
  · intro z hz
    rw [hh 0 z (by simpa using hz),h₀]
  intro a b hab
  exact ⟨hab,fun z _ => (hk z).smooth,fun z _ => (hk z).tangent,
    fun z _ => show 0 < A.len (σ z) (curveVelocity σ z) by rw [(hk z).unit]; exact one_pos⟩

end Flows.Anosov.Flow
