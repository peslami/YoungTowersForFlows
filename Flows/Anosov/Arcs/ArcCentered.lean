module

public import Flows.Anosov.Arcs.ArcCutoff

/-! # Integration along individual arcs -/

@[expose] public section
open Flows.Framework
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {P : BorelFlow M}
    {g : M → ℝ} {G α v t : ℝ}

/-- Arcs in one rectangle.
The horizontal marginal has mass one on the entire label interval. -/
structure Family (M : Type) [MetricSpace M] where
  I : Set ℝ
  J : Set ℝ
  inner : Set ℝ
  ν : Measure ℝ
  arc : ℝ → ℝ → M
  compact : IsCompact I
  connected : OrdConnected I
  inside : inner ⊆ interior I
  mass : ν univ = 1
  full : ν I = 1
  bounds : IntervalBounds ν I
  joint : ContinuousOn (fun p : ℝ × ℝ => arc p.1 p.2) (I ×ˢ J)

/-- The motion may be measurable in the initial
point. The restriction of the arc to the horizontal interval
is continuous and this interval carries the whole marginal. -/
theorem arc_integrable (b : Family M) (hv : v ∈ b.J)
    (hα : α ∈ Ioc (0 : ℝ) 1) (hg : HolderControl g α G) (t : ℝ) :
    Integrable (fun x => g (P.act t (b.arc x v))) b.ν := by
  let : IsFiniteMeasure b.ν := ⟨b.mass.trans_lt (by simp)⟩
  have hc : ContinuousOn (fun x => b.arc x v) b.I :=
    b.joint.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hv⟩)
  have hm := b.compact.measurableSet
  have hI : ∀ᵐ x ∂b.ν, x ∈ b.I := by
    exact ae_iff.mpr (show b.ν (b.Iᶜ) = 0 by
      rw [measure_compl hm (measure_ne_top _ _),b.mass,b.full,tsub_self])
  have hb : AEMeasurable (fun x => b.arc x v) b.ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem hI]
    exact hc.aemeasurable hm
  have ht : Measurable (P.act t) := P.time t
  have he := ((hg.continuous hα.1).measurable.comp ht).comp_aemeasurable hb
  exact (integrable_const (μ := b.ν) G).mono' he.aestronglyMeasurable
    (ae_of_all _ fun x => hg.bound _)

/-- Centering a bounded observable doubles the
uniform bound at most, with the total measure fixed at one. -/
theorem center_bound (μ : Measure M) (hμ : μ univ = 1) (hα : α ∈ Ioc (0 : ℝ) 1) (hg : HolderControl g α G) (x : M) :
    |g x - ∫ y, g y ∂μ| ≤ 2*G := by
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt (by simp)⟩
  have hi := (integrable_const (μ := μ) G).mono'
    (hg.continuous hα.1).aestronglyMeasurable
    (ae_of_all _ fun y => hg.bound _)
  have hm : |∫ y, g y ∂μ| ≤ G := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (integrable_const G) (fun y => ?_)).trans_eq ?_)
    · exact hg.bound _
    simp [integral_const,Measure.real,hμ]
  exact (abs_sub _ _).trans ((add_le_add (show |g x| ≤ G by simpa using hg.bound x) hm).trans_eq (two_mul _).symm)

end Flows.Anosov.Arcs
