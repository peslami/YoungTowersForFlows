module

public import Flows.Anosov.Sections.SectionTubeFactor
public import Flows.Anosov.Visits.VisitsPlateau

/-! # Arbitrarily small first-return structures for the ordinary visit -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open Manifold
open scoped NNReal Topology
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}




variable {P : Parameters A}

/-- Ordinary visits in arbitrarily small rectangles.
The transverse density is taken on the original box. The two
interval measures are normalized on the chosen rectangle. -/
theorem ordinary_star [Measure.IsOpenPosMeasure μ]
    (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (hp : ∀ t, 0 < t → A.act t (disk U.b 0) ≠ disk U.b 0)
    {β : ℝ} (hw : Weight (labels U ×ˢ labels U) β (B U hU).H) (hβ : 0 < β)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (ho : OrdinaryDisplacements P B) {e : ℝ} (he' : 0 < e) :
    ∃ Q : PlaqueDomain U, Q.origins.I ⊆ ball (0:ℝ) e ∧ Q.origins.J ⊆ ball (0:ℝ) e ∧
      0 ∈ interior Q.origins.I ∧ 0 ∈ interior Q.origins.J ∧ Q.FirstReturnStar μ 1 := by
  obtain ⟨Q,I,J,hI,hJ,hi,hj,hb,hb',hx,hy,h₁,h₂,h₃,hs,⟨ε,_,ht⟩,ρ,ζ,K,C,H⟩ :=
    small_whole U hp (B U hU).inside hv (lt_min he' U.pos)
  have hi' : 0 ∈ interior Q.origins.I := by rwa [hI]
  have hj' : 0 ∈ interior Q.origins.J := by rwa [hJ]
  refine ⟨Q,hI.symm ▸ (hb.trans (ball_subset_ball (min_le_left _ _))),
    hJ.symm ▸ (hb'.trans (ball_subset_ball (min_le_left _ _))),hi',hj',?_⟩
  obtain ⟨t,ht₀,ht₁⟩ := exists_between (lt_min U.pos (one_pos : (0:ℝ) < 1))
  obtain ⟨hz,hz',hz''⟩ := center_height h₁ h₂ h₃ ht₀ (lt_min_iff.mp ht₁).1
  obtain ⟨χ,hχ,⟨D,hh⟩,hm,hc,hl,hu⟩ := tube_factor (Q := Q) (c := 1) hz
    (by rw [hz']; exact hi') (by rw [hz']; exact hj')
    (by rw [hz'']; exact ⟨ht₀,(lt_min_iff.mp ht₁).2⟩)
  have hpos := hχ.ordinary (μ := μ) hm
  obtain ⟨a,ha,ha'⟩ := exists_between (div_pos hpos (by norm_num : (0:ℝ) < 3))
  have hIb := hb.trans (ball_subset_ball (min_le_right _ _))
  have hJb := hb'.trans (ball_subset_ball (min_le_right _ _))
  obtain ⟨hk,hX,hD⟩ := ho U hU 0 I 0 J.left J.right J.left J.right J.lt Subset.rfl
    (interior_subset hj) hIb hJb χ hχ ⟨D,hh⟩ hc
  rw [hI] at hl
  let F : M → ℝ := fun _ => -1
  have hF : HolderControl F 1 1 := ⟨zero_le_one,by simp [F],by simp [F]⟩
  have hn : (∫ x, F x ∂μ) < 0 := by simp [F,integral_const,Measure.real,hμ]
  obtain ⟨hφ,hφ'⟩ := constant_cutoff A F χ
  refine measured_star B hU H hw hs ht hv he hμ hβ hx hy hI.symm hJ.symm
    (J := J.closed) hJ.subset J.lt hIb hJb h₁ h₂ h₃ one_pos hF hn hχ hh hφ (.inr rfl)
    ha (by rwa [hφ']) hk hl (by rwa [hφ']) ?_ ?_
  · rw [hφ']
    exact hu χ (fun _ => id) _ hX
  · rw [hφ']
    exact hD hl a ha ha'
