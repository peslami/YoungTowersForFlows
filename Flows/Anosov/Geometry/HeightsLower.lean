module

public import Flows.Anosov.Geometry.HeightsClock
public import Flows.Anosov.Plante.CircuitCriterion

/-! # Minimum displacement in a short time -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Local lower bound.
Combine the change of the time coordinate with its Lipschitz estimate. -/
theorem lower_near (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ ball p r, ∀ t : ℝ, |t| < r →
      r * |t| ≤ dist (A.act t q) q := by
  obtain ⟨b,hb,hp⟩ := A.hasBoxes p
  obtain ⟨C,hC,h⟩ := time_bound hb hp
  have hc : Continuous (fun y : M × ℝ => (A.act y.2 y.1,y.1)) :=
    (A.joint.comp continuous_swap).prodMk continuous_fst
  have ht := hc.tendsto (p,0)
  simp only [A.zero] at ht
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ((ht.eventually h).and (translate hb hp))
  refine ⟨min r C⁻¹,lt_min hr (inv_pos.mpr hC),?_⟩
  intro q hq t hu
  obtain ⟨ha,hb'⟩ := @hh (q,t) (by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt ((lt_min_iff.mp hq).1) ((lt_min_iff.mp hu).1))
  change dist (time b (A.act t q)) (time b q) ≤ C * dist (A.act t q) q at ha
  rw [hb',Real.dist_eq,add_sub_cancel_left] at ha
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
    ((inv_mul_le_iff₀ hC).mpr ha)

/-- Uniform lower bound.
Take the minimum radius from a finite covering family. -/
theorem lower :
    ∃ r : ℝ, 0 < r ∧ ∀ q : M, ∀ t : ℝ, |t| < r → r * |t| ≤ dist (A.act t q) q := by
  let := A.compact
  let := A.connected
  choose r hr h using lower_near A
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun p => ball p (r p))
    (fun _ => isOpen_ball) (fun p _ => mem_iUnion.mpr ⟨p,mem_ball_self (hr p)⟩)
  have hc (q : M) := mem_iUnion₂.mp (hs (mem_univ q))
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨i,hi,_⟩ := hc p
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image s r ⟨i,hi⟩
  refine ⟨r j,hr j,?_⟩
  intro q t ht
  obtain ⟨k,hk,hq⟩ := hc q
  exact le_trans (mul_le_mul_of_nonneg_right (hj k hk) (abs_nonneg _))
    (h k q hq t (ht.trans_le (hj k hk)))

end Flows.Anosov.Flow.Heights
