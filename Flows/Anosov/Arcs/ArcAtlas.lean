module

public import Flows.Anosov.Arcs.ArcIntervalEstimate

/-! # Common constants for the two finite atlases of arcs -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Arcs
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M} {μ : Measure M} {γ α : ℝ}
    {ι κ : Type*} [Finite ι] [Finite κ]

/-- Both estimates at prescribed constants.
The interval estimate uses the mass of the actual interval, including
its chosen endpoints. The weight is tested on the whole label interval. -/
def AtRate (P : BorelFlow M) (μ : Measure M) (b : Family M) (γ α C c : ℝ) : Prop :=
  ∀ v ∈ b.J, ∀ g G, HolderControl g α G →
    ∀ t : ℝ, 0 ≤ t →
    (∀ f : ℝ → ℝ, Function.support f ⊆ b.inner → ∀ F,
      HolderControl (fun x : b.I => f x) γ F →
      |(∫ x, f x * g (P.act t (b.arc x v)) ∂b.ν) -
        (∫ x, f x ∂b.ν) * (∫ x, g x ∂μ)| ≤ C * Real.exp (-c*t) * F * G) ∧
    ∀ D, OrdConnected D → D ⊆ b.inner → (interior D).Nonempty →
      |(∫ x in D, g (P.act t (b.arc x v)) ∂b.ν) / b.ν.real D - ∫ x, g x ∂μ| ≤
        C * Real.exp (-c*t) / b.ν.real D * G

/-- Changing the common constants.
An increase in the prefactor and a decrease in the exponent preserve
both estimates at every nonnegative time. -/
theorem AtRate.mono {b : Family M} {C c K p : ℝ} (h : AtRate P μ b γ α C c)
    (hC : 0 < C) (hK : C ≤ K) (hp : p ≤ c) : AtRate P μ b γ α K p := by
  intro v hv g G hg t ht
  have he : C * Real.exp (-c*t) ≤ K * Real.exp (-p*t) :=
    mul_le_mul hK (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) ht))
      (Real.exp_pos _).le (hC.le.trans hK)
  obtain ⟨hw,hi⟩ := h v hv g G hg t ht
  constructor
  · intro f hs F hf
    exact (hw f hs F hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hf.nonneg) hg.nonneg)
  intro D hd hs hn
  exact (hi D hd hs hn).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he measureReal_nonneg) hg.nonneg)

/-- Uniform constants over a finite family.
Each box may have its own inner interval. Adjoining one to the
exponents permits the empty family as well. -/
theorem uniform_arcs (b : ι → Family M) (h : ∀ i, Estimates P μ (b i))
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i, AtRate P μ (b i) γ α C c := by
  choose C c hC hc he using fun i => h i γ α hγ hα
  obtain ⟨K,hK⟩ := (finite_range C).bddAbove
  obtain ⟨p,hp,hm⟩ := ((finite_range c).insert 1).isCompact.exists_isMinOn
    (insert_nonempty _ _) continuousOn_id
  have ht : 0 < p := by
    rcases hp with rfl | ⟨i,rfl⟩
    · exact one_pos
    exact hc i
  refine ⟨max 1 K,p,one_pos.trans_le (le_max_left _ _),ht,fun i => ?_⟩
  exact AtRate.mono (he i) (hC i) ((hK (mem_range_self i)).trans (le_max_right _ _))
    (hm (Or.inr (mem_range_self i)))

variable [BorelSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Both directions of time.
The second atlas consists of unstable arcs for the backward flow.
At time t its action on these stable arcs of the original flow is
the original action at time −t. Both atlases use the same measure. -/
theorem atlas_arcs (b : ι → Family M) (b' : κ → Family M)
    (hf : ∀ i, Estimates A.borelFlow μ (b i))
    (hr : ∀ j, Estimates A.backward.borelFlow μ (b' j))
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (∀ i, AtRate A.borelFlow μ (b i) γ α C c) ∧
      ∀ j, AtRate A.backward.borelFlow μ (b' j) γ α C c := by
  obtain ⟨C,c,hC,hc,h₁⟩ := uniform_arcs b hf hγ hα
  obtain ⟨K,p,hK,hp,h₂⟩ := uniform_arcs b' hr hγ hα
  exact ⟨max C K,min c p,hC.trans_le (le_max_left _ _),lt_min hc hp,
    fun i => (h₁ i).mono hC (le_max_left _ _) (min_le_left _ _),
    fun j => (h₂ j).mono hK (le_max_right _ _) (min_le_right _ _)⟩

end Flows.Anosov.Arcs
