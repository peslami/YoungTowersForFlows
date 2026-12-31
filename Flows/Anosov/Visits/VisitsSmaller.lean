module

public import Flows.Anosov.Visits.VisitsSplit

/-! # Product estimates near a given point -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Product chart.
Specify a bounded transverse density and time disintegration near the chosen point. -/
structure ProductChart (A : Flow M) (μ : Measure M) (p : M) where
  b : Chart M
  adapted : A.Adapted b
  source : p ∈ b.source
  m : Measure (ℝ × ℝ)
  ν : Measure ℝ
  σ : Measure ℝ
  finite : IsFiniteMeasure m
  first : IsFiniteMeasure ν
  second : IsFiniteMeasure σ
  time : InBox μ b m
  I : Set ℝ
  J : Set ℝ
  firstOpen : IsOpen I
  secondOpen : IsOpen J
  labels : (b p).1 ∈ I ×ˢ J
  H : ℝ × ℝ → ℝ
  c : ℝ
  C : ℝ
  density : Density m ν σ I J H c C

variable [IsFiniteMeasure μ]

/-- Neighborhood product estimate.
Restrict to labels with uniform strong lifts and use the box estimate. -/
theorem neighborhood_product {p : M} (W : ProductChart A μ p)
    {α : ℝ} (ha : 0 < α) (hF : Framework.HolderControl F α B) :
    ∃ (E : Set M) (D : ℝ), IsOpen E ∧ p ∈ E ∧ 0 < D ∧
      ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      (∫ x in E, past A F ρ t x * future A F ρ u x ∂μ) ≤
        D * (∫ x, past A F ρ t x ∂μ) * ∫ x, future A F ρ u x ∂μ := by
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
  obtain ⟨K,hk,hK⟩ := variation hF ha W.adapted N hd hl
  obtain ⟨D,hd',hD⟩ := local_product W.time
    (smaller_density W.density (show U ⊆ W.I from inter_subset_left)
      (show V ⊆ W.J from inter_subset_left)) hu.measurableSet hv.measurableSet
      measurableSet_Ioo (by rw [Real.volume_Ioo]; finiteness) hd hk
  refine ⟨W.b.symm '' R,D,W.b.isOpen_image_symm_of_subset_target
    ((hu.prod hv).prod isOpen_Ioo) hd,?_,hd',?_⟩
  · exact ⟨W.b p,⟨⟨⟨W.labels.1,mem_ball_self N.radius⟩,
      ⟨W.labels.2,mem_ball_self N.radius⟩⟩,hp.2⟩,W.b.left_inv W.source⟩
  intro ρ hr t ht u ht'
  obtain ⟨hp,hq,hpq⟩ := factors (μ := μ) A (hF.continuous ha) ρ t u
  exact hD _ _ hp hq hpq (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    (hK ρ hr t ht u ht')


end Flows.Anosov.Visits
