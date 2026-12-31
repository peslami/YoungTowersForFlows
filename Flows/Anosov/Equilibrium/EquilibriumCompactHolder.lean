module

public import Flows.Anosov.Equilibrium.EquilibriumGeometricRate
public import Flows.Framework.Plaques.HolderEnvelope

/-! # Hölder bounds from local estimates -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
variable {X : Type} [MetricSpace X] {f : X → ℝ} {α : ℝ}

/-- Pairs of points.
Use continuity away from the diagonal. -/
theorem all_pairs (hα : 0 < α)
    (h : ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : X × X in 𝓝 (p,p),
      |f u.1-f u.2| ≤ B * dist u.1 u.2 ^ α) :
    Continuous f ∧ ∀ z : X × X, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : X × X in 𝓝 z,
      |f u.1-f u.2| ≤ B * dist u.1 u.2 ^ α := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨K,_,hk⟩ := h x
    have hu : ContinuousAt (fun y => (y,x)) x := continuousAt_id.prodMk continuousAt_const
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) (g := fun y => K * dist y x ^ α)
    · filter_upwards [hu.eventually hk] with y hy
      rw [Real.dist_eq]
      exact hy
    have hd : Continuous (fun y => K * dist y x ^ α) :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
        (continuous_id.dist continuous_const))
    simpa [Real.zero_rpow hα.ne'] using hd.tendsto x
  refine ⟨hc,?_⟩
  rintro ⟨x,y⟩
  by_cases hxy : x = y
  · subst y; exact h x
  let d := fun z : X × X => dist z.1 z.2 ^ α
  let a := fun z : X × X => |f z.1-f z.2|
  have hd : Continuous d := (Real.continuous_rpow_const hα.le).comp
    (continuous_fst.dist continuous_snd)
  have ha : Continuous a := ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have hp : 0 < d (x,y) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  have hg := ha.continuousAt.div hd.continuousAt hp.ne'
  let B := a (x,y)/d (x,y) + 1
  have hb : a (x,y) / d (x,y) < B := lt_add_one _
  refine ⟨B,(div_nonneg (abs_nonneg _) hp.le).trans hb.le,?_⟩
  filter_upwards [hg.eventually (ge_mem_nhds hb),hd.continuousAt.eventually (lt_mem_nhds hp)]
    with u hu hv
  exact (div_le_iff₀ hv).mp hu

/-- Compact Hölder bound.
Extract finitely many estimates on the product. -/
theorem compact_holder [CompactSpace X] (hα : 0 < α)
    (h : ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : X × X in 𝓝 (p,p),
      |f u.1-f u.2| ≤ B * dist u.1 u.2 ^ α) :
    ∃ K : ℝ, Framework.HolderControl f α K := by
  classical
  obtain ⟨hc,g⟩ := all_pairs hα h
  choose B hb hB using g
  let U := fun z => {u : X × X | |f u.1-f u.2| ≤ B z * dist u.1 u.2 ^ α}
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun z _ => hB z)
  obtain ⟨A,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let L := ∑ z ∈ t, B z
  have hL : 0 ≤ L := Finset.sum_nonneg (fun z _ => hb z)
  refine ⟨max A L,hL.trans (le_max_right _ _),fun x => (ha x trivial).trans (le_max_left _ _),
    fun x y => ?_⟩
  rw [Real.norm_eq_abs]
  obtain ⟨w,hw,hxy⟩ := mem_iUnion₂.mp (ht (mem_univ (x,y)))
  have hl : B w ≤ L := Finset.single_le_sum (f := B) (fun z _ => hb z) hw
  exact le_trans hxy (mul_le_mul_of_nonneg_right (hl.trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg α))

end Flows.Anosov.Flow.Normal
