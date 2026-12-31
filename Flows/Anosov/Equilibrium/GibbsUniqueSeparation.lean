module

public import Flows.Anosov.Equilibrium.GibbsUniqueEnergy
public import Flows.Anosov.Visits.VisitsGlobal

/-! # Distinguishing two measures by a Hölder observable -/

@[expose] public section
open Set Metric Filter Real MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ ν : Measure M} {ε : ℝ}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Separation by a Lipschitz function.
A compact part of a Borel set for one measure has greater mass
than an open neighborhood for the other. -/
theorem distinguish [CompactSpace M] (hm : μ univ = 1) (hn : ν univ = 1)
    (he : ν ≠ μ) :
    ∃ (f : M → ℝ) (B : ℝ), HolderControl f 1 B ∧
      (∫ x, f x ∂μ) < 0 ∧ 0 ≤ ∫ x, f x ∂ν := by
  classical
  have hh : ¬ν ≤ μ := fun h => he (Measure.eq_of_le_of_measure_univ_eq h (hn.trans hm.symm))
  rw [Measure.le_iff] at hh
  push Not at hh
  obtain ⟨S,hs,h⟩ := hh
  obtain ⟨K,hK,hk,hk'⟩ := hs.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) h
  obtain ⟨U,hu,ho,ht⟩ := S.exists_isOpen_lt_of_lt _ hk'
  obtain ⟨r,hr,hb⟩ := hk.exists_thickening_subset_open ho (hK.trans hu)
  have hne : K.Nonempty := nonempty_of_measure_ne_zero (bot_le.trans_lt ht).ne'
  let g := fun x => max (r-infDist x K) 0
  have hp : 0 ≤ g := fun x => le_max_right _ _
  have hg (x) : g x ≤ r := max_le (sub_le_self _ infDist_nonneg) hr.le
  have hv (x y) : |g x - g y| ≤ dist x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm,abs_le]
    constructor
    · linarith only [infDist_le_infDist_add_dist (s := K) (x := y) (y := x),dist_comm x y]
    linarith only [infDist_le_infDist_add_dist (s := K) (x := x) (y := y)]
  have hcont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [Real.dist_eq] using hv x y)).continuous
  have hi (ξ : Measure M) [IsFiniteMeasure ξ] : Integrable g ξ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow : r * ν.real K ≤ ∫ x, g x ∂ν := by
    refine le_trans (b := ∫ x in K, g x ∂ν) ?_ (setIntegral_le_integral (hi ν) (ae_of_all _ hp))
    refine setIntegral_ge_of_const_le_real hk.measurableSet (measure_ne_top _ _) ?_ (hi ν).integrableOn
    intro x hx
    simp [g,infDist_zero_of_mem hx]
  have hhigh : (∫ x, g x ∂μ) ≤ r * μ.real U := by
    have hout (x) (hx : x ∉ U) : g x = 0 :=
      max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h' =>
        hx (hb ((mem_thickening_iff_infDist_lt hne).mpr h'))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hu' := setIntegral_mono_on (hi μ).integrableOn (integrable_const (μ := μ) r).integrableOn
      ho.measurableSet (fun x _ => hg x)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at hu'
  let a := r * ν.real K
  refine ⟨fun x => g x - a,r + |a| + 1,⟨by positivity,?_,?_⟩,?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp x)]; linarith [hg x])
  · intro x y
    rw [Real.norm_eq_abs,sub_sub_sub_cancel_right,rpow_one]
    exact (hv x y).trans (le_mul_of_one_le_left dist_nonneg (by linarith [abs_nonneg a]))
  · rw [integral_sub (hi μ) (integrable_const _),integral_const,smul_eq_mul,measureReal_def,
      hm,ENNReal.toReal_one,one_mul]
    exact sub_neg.mpr (hhigh.trans_lt (mul_lt_mul_of_pos_left
      (ENNReal.toReal_strict_mono (measure_ne_top _ _) ht) hr))
  rw [integral_sub (hi ν) (integrable_const _),integral_const,smul_eq_mul,measureReal_def,
    hn,ENNReal.toReal_one,one_mul]
  exact sub_nonneg.mpr hlow

variable [ChartedSpace Space M] {A : Flow M} {φ : M → ℝ} {P : ℝ}

/-- Uniqueness by the strict energy gap.
The local product charts and ergodicity are used for the reference
measure only. The competing measure is arbitrary and invariant. -/
theorem LowerGibbs.unique (hg : A.LowerGibbs μ φ P) (hm : A.Invariant μ)
    (he : Visits.Ergodic A μ) (hb : ∀ p, Nonempty (Visits.ProductChart A μ p))
    (hn : A.Equilibrium φ ν) (hp : (P : EReal) ≤ A.energy φ μ) :
    ν = μ := by
  let _ := A.compact
  by_contra h
  obtain ⟨f,B,hf,hl,hu⟩ := distinguish hm.1 hn.2.1.1 h
  obtain ⟨ρ,hρ,g⟩ := Visits.exponential hm.2 he hm.1 hb one_pos hf hl
  obtain ⟨C,c,hC,hc,hg'⟩ := g ρ ⟨hρ,le_rfl⟩
  obtain ⟨α,K,ha,_,hφ⟩ := hn.1
  have hs := hg.energy_gap hφ ha hf one_pos hρ hC hc hg' hn.2.1 hu
  exact (show P-c/2 < P by linarith).not_ge
    (EReal.coe_le_coe_iff.mp ((hp.trans (hn.2.2 μ hm)).trans hs))

end Flows.Anosov.Flow
