module

public import Flows.Anosov.Equilibrium.GibbsEntropyCells

/-! # Equilibrium from upper bounds in open boxes -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {φ : M → ℝ} {P α K : ℝ}

/-- Local upper Gibbs estimate.
On each open box bound the mass of a Borel set whose points follow
one orbit through the final time. The scale and constant may vary
from box to box. -/
def LocalGibbs (A : Flow M) (μ : Measure M) (φ : M → ℝ) (P : ℝ) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ n : ℕ, 0 < n → ∀ E ⊆ U, MeasurableSet E → ∀ x ∈ E,
      (∀ y ∈ E, ∀ t ∈ Icc (0:ℝ) n, dist (A.act t x) (A.act t y) < r) →
      μ.real E ≤ C * exp (A.logCost φ P n x)

/-- Uniform scale.
Choose a finite subcover and reduce the tracking radius to a Lebesgue
number of the cover, so that every initial set lies in a single box. -/
theorem LocalGibbs.uniform (h : A.LocalGibbs μ φ P) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ E : Set M, MeasurableSet E →
    ∀ x ∈ E, (∀ y ∈ E, ∀ t ∈ Icc (0:ℝ) n, dist (A.act t x) (A.act t y) < δ) →
    μ.real E ≤ C * exp (A.logCost φ P n x) := by
  classical
  let _ := A.compact
  let _ := A.connected
  choose U ho hu r C hr hc hf using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  have hcov : univ ⊆ ⋃ p : s, U p.val := by
    intro x hx
    obtain ⟨p,hp,hy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hy⟩
  obtain ⟨d,hd,hb⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun p : s => ho p.val) hcov
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  obtain ⟨u,hu',_⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image s r ⟨u,hu'⟩
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image s C ⟨u,hu'⟩
  refine ⟨min d (r v),C w,lt_min hd (hr v),hc w,?_⟩
  intro n hn E he x hx ht
  obtain ⟨p,hp⟩ := hb x (mem_univ _)
  have hE : E ⊆ U p.val := by
    intro y hy
    apply hp
    have hh := ht y hy 0 ⟨le_rfl,by positivity⟩
    rw [A.zero,A.zero,dist_comm] at hh
    exact (lt_min_iff.mp hh).1
  refine (hf p.val n hn E hE he x hx ?_).trans
    (mul_le_mul_of_nonneg_right (hw _ p.property) (exp_pos _).le)
  intro y hy t ht'
  exact (lt_min_iff.mp (ht y hy t ht')).2.trans_le (hv _ p.property)

variable [BorelSpace M]

/-- One finite partition for every duration.
Apply the uniform estimate to the full cell of the refined partition. -/
theorem LocalGibbs.partition (h : A.LocalGibbs μ φ P) :
    ∃ q : Partition M, ∃ C > 0, A.UpperGibbs μ φ P C q := by
  obtain ⟨δ,C,hd,hc,hg⟩ := h.uniform
  obtain ⟨q,hq⟩ := A.small_words hd
  refine ⟨q,C,hc,fun n hn => ae_of_all _ fun x => ?_⟩
  exact hg n hn (A.word q n ⁻¹' {A.word q n x})
    (A.measurable_word q n (measurableSet_singleton _)) x rfl
    (fun y hy => hq n hn x y (Eq.symm hy))

/-- Equilibrium from local mass estimates.
No particular partition or mesh is required as input. -/
theorem LocalGibbs.equilibrium (hg : A.LocalGibbs μ φ P) (h : A.Invariant μ)
    (hφ : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1)
    (hp : A.pressure φ ≤ (P : EReal)) : A.Equilibrium φ μ := by
  obtain ⟨q,C,hc,hq⟩ := hg.partition
  exact hq.equilibrium hc h hφ ha hp

end Flows.Anosov.Flow
