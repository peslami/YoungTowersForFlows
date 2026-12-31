module

public import Flows.Anosov.Visits.VisitsBorelSplit

/-! # Weighted product estimate on a chart -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {G : M → ℝ} {H L C τ : ℝ}

/-- Local doubled estimate.
Apply the complementary plaque comparisons before separating the cost and the future. -/
theorem ExpenseVariation.local_bound (h : ExpenseVariation A F G L)
    (ht : ∀ s, MeasurePreserving (A.act s) μ μ) (hm : μ univ = 1)
    (hF : Continuous F) (hG : Measurable G) (hg : ∀ x, |G x| ≤ H)
    (hf : ∀ᵐ x ∂μ, improper A F x ≠ ∞) (hC : 0 ≤ C)
    (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C)
    {p : M} (W : ProductChart A μ p) :
    ∃ (E : Set M) (D : ℝ), IsOpen E ∧ p ∈ E ∧ 0 < D ∧
      ∀ ρ ∈ Ioc (0:ℝ) 1, (2*ρ)*L ≤ τ → ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      (∫ x in E, past A G ρ t x * future A G ρ u x ∂μ) ≤
        D * moment A μ G ρ t * √(moment A μ G (2*ρ) u) := by
  obtain ⟨a,d,s,_,_,hs,he⟩ := W.adapted.1
  have hp := W.b.map_source W.source
  rw [he] at hp
  have hz : ((W.b p).1,(0:ℝ)) ∈ W.b.target := by
    rw [he]
    exact ⟨hp.1,neg_lt_zero.mpr hs,hs⟩
  obtain ⟨N⟩ := Heights.neighborhood W.adapted hz zero_lt_one
  let U := W.I ∩ ball (W.b p).1.1 N.ρ
  let V := W.J ∩ ball (W.b p).1.2 N.ρ
  let T := Ioo (-s) s
  let R := (U ×ˢ V) ×ˢ T
  have hu : IsOpen U := W.firstOpen.inter isOpen_ball
  have hv : IsOpen V := W.secondOpen.inter isOpen_ball
  have hl : MapsTo Prod.fst R (ball (W.b p).1 N.ρ) := by
    intro z h
    rw [mem_ball,Prod.dist_eq]
    exact max_lt h.1.1.2 h.1.2.2
  have hd : R ⊆ W.b.target := by
    intro z h
    have hx := (N.control _ (hl h) _ (hl h) 0 (by simpa using N.height)).1
    rw [he] at hx ⊢
    exact ⟨hx.1,h.2⟩
  have : IsFiniteMeasure W.m := W.finite
  have : IsFiniteMeasure W.ν := W.first
  have : IsFiniteMeasure W.σ := W.second
  obtain ⟨K,hk,hK⟩ := h W.adapted N hd hl
  obtain ⟨D,hd',hD⟩ := weighted_local W.time
    (smaller_density W.density (show U ⊆ W.I from inter_subset_left)
      (show V ⊆ W.J from inter_subset_left)) hu.measurableSet hv.measurableSet
      measurableSet_Ioo (by rw [Real.volume_Ioo]; finiteness) hd hk
  refine ⟨W.b.symm '' R,D * √(exp τ * (1+C)),W.b.isOpen_image_symm_of_subset_target
    ((hu.prod hv).prod isOpen_Ioo) hd,?_,by positivity,?_⟩
  · exact ⟨W.b p,⟨⟨⟨W.labels.1,mem_ball_self N.radius⟩,
      ⟨W.labels.2,mem_ball_self N.radius⟩⟩,hp.2⟩,W.b.left_inv W.source⟩
  intro ρ hr hρ t ht' u hu'
  obtain ⟨hip,hipq,hp',_⟩ := split_borel ht hG hg ρ ht' hu'
  obtain ⟨hiq,hq⟩ := weighted_future A hF hm hρ hC hi hG hg hu'
  let X := fun x => past A G ρ t x / expense A F L ρ x
  let Y := fun x => expense A F L ρ x * future A G ρ u x
  have hx (x) : 0 ≤ X x := div_nonneg (exp_pos _).le (exp_pos _).le
  have hy (x) : 0 ≤ Y x := mul_nonneg (exp_pos _).le (exp_pos _).le
  have heq : (fun x => X x * Y x) = (fun x => past A G ρ t x * future A G ρ u x) := by
    funext x
    unfold X Y
    rw [← mul_assoc,div_mul_cancel₀ _ (show expense A F L ρ x ≠ 0 from (exp_pos _).ne')]
  have hxy := hD (past A G ρ t) Y X Y _ hip hiq (heq.symm ▸ hipq)
    (fun _ => (exp_pos _).le) hy hx hy hf (hK ρ hr t ht' u hu')
  rw [heq,← hp'] at hxy
  refine hxy.trans ?_
  have hn : 0 ≤ moment A μ G ρ t := integral_nonneg fun _ => (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ D * moment A μ G ρ t)).trans_eq
    (by ring)

end Flows.Anosov.Visits
