module

public import Flows.Anosov.RelativeMotion.RelativeTrackedJac
public import Flows.Anosov.RelativeMotion.RelativeThickening

/-! # Integrating the Jacobian over unstable labels -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {U : Box A} {y : ℝ}

/-- Continuity on a projected unstable plaque.
Restrict the Jacobian to a fixed stable label. -/
theorem disk_jac_continuous (h : Reference A V) (T : ℝ) (hy : y ∈ ball (0:ℝ) U.r) :
    ContinuousOn (fun x => ENNReal.ofReal (h.jac T (disk U.b (x,y)))) (ball (0:ℝ) U.r) := by
  intro x hx
  have ht := U.toWindow.disk_target (z := (x,y)) ⟨subset_closure hx,subset_closure hy⟩
  have hd : ContinuousAt (fun u => disk U.b (u,y)) x :=
    (U.b.symm.continuousAt ht).comp (f := fun u => ((u,y),(0:ℝ)))
      (x := x) ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
  exact (ENNReal.continuous_ofReal.continuousAt.comp
    ((jac_continuous h T).continuousAt.comp hd)).continuousWithinAt

/-- Uniform integral bound.
Thicken the plaque in the stable and time directions. -/
theorem Parameters.disk_integral (P : Parameters A) (h : Reference A V)
    (hu : U ∈ P.s) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y ∈ ball (0:ℝ) U.r, ∀ n : ℕ,
      (∫⁻ x in ball (0:ℝ) U.r, ENNReal.ofReal (h.jac n (disk U.b (x,y)))) ≤ C := by
  obtain ⟨B,hB,hb⟩ := P.box_integral h U
  obtain ⟨L,hL,hl⟩ := P.tracked_jac h U.r
  let d := min U.r P.δ / 2
  have hd : 0 < d := half_pos (lt_min U.pos P.short)
  have hr : d < U.r := (half_lt_self (lt_min U.pos P.short)).trans_le (min_le_left _ _)
  have hs : 2*d ≤ P.δ := by
    unfold d
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact min_le_right _ _
  let m := ENNReal.ofReal d * ENNReal.ofReal d
  have hp : m ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hd).ne' (ENNReal.ofReal_pos.mpr hd).ne'
  have hm : m < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨m⁻¹ * (ENNReal.ofReal L * B), ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB),?_⟩
  intro y hy n
  let I := ball (0:ℝ) U.r
  let K := Icc (0:ℝ) d
  obtain ⟨J,ho,hJ,hy',hi,hj,hv⟩ := stable_interval hd hr hy
  have ht (t : ℝ) (ht : t ∈ K) : |t| ≤ U.r := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans hr.le
  let E := (I ×ˢ J) ×ˢ K
  have he : E ⊆ closedBall (0:Coordinates) (2*U.r) := by
    intro z hz
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (U.toWindow.closed ⟨subset_closure hz.1.1,subset_closure (hi hz.1.2)⟩) ?_
    change dist z.2 (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero]
    linarith [ht _ hz.2,U.pos]
  let f := fun x => ENNReal.ofReal (h.jac n (disk U.b (x,y)))
  let g := fun z => ENNReal.ofReal (h.jac n (U.b.symm z))
  have ha : (∫⁻ z in E, f z.1.1) ≤ ∫⁻ z in E, ENNReal.ofReal L * g z := by
    apply setLIntegral_mono' ((isOpen_ball.measurableSet.prod hJ).prod measurableSet_Icc)
    rintro ⟨⟨x,z⟩,t⟩ hz
    obtain ⟨R,S,hS,hx,hR⟩ := (P.limits _ hu I Subset.rfl J hi ho y hy').2
      (hj.trans (ball_subset_ball hs)) x hz.1.1 n
    have hi := hl U n R S hS x hx x hx y (hR hy') z (hR hz.1.2)
      0 (by rw [abs_zero]; exact U.pos.le) t (ht t hz.2) n le_rfl
    rw [A.zero,disk,disk,← U.adapted.2.2.2.1 (x,z) t (U.outer (he hz))] at hi
    unfold g
    rw [← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal hi
  rw [thickening isOpen_ball.measurableSet hJ measurableSet_Icc (disk_jac_continuous h n hy),
    hv,Real.volume_Icc,sub_zero,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ha
  have hh : m * (∫⁻ x in I, f x) ≤ ENNReal.ofReal L * B :=
    ha.trans (mul_le_mul_right (by exact (lintegral_mono_set he).trans (hb n)) _)
  have hk := mul_le_mul_right hh (m⁻¹)
  rwa [← mul_assoc,ENNReal.inv_mul_cancel hp hm.ne,one_mul] at hk

variable {q : ℝ}

/-- Geometric series.
Integrate the sum and deduce summability for almost every unstable label. -/
theorem Parameters.disk_series (P : Parameters A) (h : Reference A V)
    (hu : U ∈ P.s) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y ∈ ball (0:ℝ) U.r,
      (∫⁻ x in ball (0:ℝ) U.r, ∑' i : ℕ,
        ENNReal.ofReal (q^i * h.jac i (disk U.b (x,y)))) ≤ C ∧
      ∀ᵐ x ∂volume.restrict (ball (0:ℝ) U.r),
        Summable (fun i : ℕ => q^i * h.jac i (disk U.b (x,y))) := by
  obtain ⟨B,hB,hb⟩ := P.disk_integral h hu
  let Q := ENNReal.ofReal q
  have hQ : Q < 1 := ENNReal.ofReal_lt_one.mpr hq'
  refine ⟨(1-Q)⁻¹ * B,ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (tsub_pos_of_lt hQ)) hB,?_⟩
  intro y hy
  let I := ball (0:ℝ) U.r
  let f := fun i : ℕ => fun x => ENNReal.ofReal (q^i * h.jac i (disk U.b (x,y)))
  have hm (i) : AEMeasurable (f i) (volume.restrict I) := by
    simp only [f,ENNReal.ofReal_mul (pow_nonneg hq _)]
    exact ((disk_jac_continuous h i hy).aemeasurable isOpen_ball.measurableSet).const_mul _
  have hb' : (∫⁻ x in I, ∑' i, f i x) ≤ (1-Q)⁻¹ * B := by
    rw [lintegral_tsum hm,← ENNReal.tsum_geometric,← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro i
    simp only [f,ENNReal.ofReal_mul (pow_nonneg hq _),ENNReal.ofReal_pow hq,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact mul_le_mul_right (hb y hy i) _
  refine ⟨hb',?_⟩
  have hf := hb'.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (tsub_pos_of_lt hQ)) hB)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf.ne] with x hx
  simpa only [f,ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq _) (h.jac_pos _ _).le)] using
    ENNReal.summable_toReal hx.ne

end Flows.Anosov.Relative
