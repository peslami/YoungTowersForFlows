module

public import Flows.Anosov.RelativeMotion.RelativeNearBlock
public import Flows.Anosov.RelativeMotion.RelativePrefix

/-! # Varying the weight of a finite block -/

@[expose] public section
open Set Real Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {T : Chain A}
    {a b x y l ε : ℝ} {I J : Set ℝ} {W : ℝ → ℝ → ℝ}

/-- Mean estimate.
Control an interval average by a uniform error. -/
theorem mean_close {F : ℝ → ℝ} {c : ℝ} (hab : a < b)
    (hf : ContinuousOn F (Icc a b)) (he : ∀ v ∈ Icc a b, dist (F v) c ≤ ε) :
    dist ((∫ v in a..b, F v) / (b-a)) c ≤ ε := by
  have hp := sub_pos.mpr hab
  have hi : IntervalIntegrable F volume a b :=
    (show ContinuousOn F (uIcc a b) by rwa [uIcc_of_le hab.le]).intervalIntegrable
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,div_le_iff₀ (abs_pos.mpr hp.ne'),
    ← smul_eq_mul,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [← dist_eq_norm]
  exact he v (by simpa only [uIcc_of_le hab.le] using uIoc_subset_uIcc hv)

/-- Change of weight.
Isolate the coefficient of the varying weight. -/
theorem Chain.block_change (T : Chain A) (f g : ℝ → ℝ) (y : ℝ) (m : ℕ) (v z : ℝ) :
    T.block f y m (v,z) - T.block g y m (v,z) =
      (g z - f z) * T.block (fun _ => 0) y m (v,y) := by
  simp only [Chain.block,Chain.adjusted,zero_mul,sub_zero,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Continuity of averages.
Vary the interval and its reference label simultaneously. -/
theorem Stops.moving (h : Stops P U T x J l) (hy : y ∈ J) (hj : IsCompact J)
    (hx : x ∈ I) (hw : UniformOn I J W) (hc : ContinuousOn (W x) J)
    (m : ℕ) (hε : 0 < ε) :
    ∃ d > 0, ∀ a b : ℝ, a < b → Icc a b ⊆ ball x d →
      ∀ u ∈ Icc a b, u ∈ I → ∀ z ∈ J,
        dist ((∫ v in a..b, T.block (W u) y m (v,z)) / (b-a))
          (T.block (W x) y m (x,z)) ≤ ε := by
  obtain ⟨c,hc',hf⟩ := h.near hc hy hj m
  obtain ⟨r,hr,hg⟩ := h.near (w := fun _ => 0) continuousOn_const hy hj m
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod hj).exists_bound_of_continuousOn hg
  obtain ⟨e,he,he'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hj).uniformContinuousOn_of_continuous hf) _ (half_pos hε)
  have hp : 0 < |K|+1 := by positivity
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhdsWithin_iff.mp
    (hw x hx _ (div_pos (half_pos hε) hp))
  refine ⟨min (min c r) (min e s),lt_min (lt_min hc' hr) (lt_min he hs),?_⟩
  intro a b hab hi u hu hu' z hz
  have hu₁ := (lt_min_iff.mp (mem_ball.mp (hi hu))).2
  have hw' := @hs' u ⟨(lt_min_iff.mp hu₁).2,hu'⟩ z hz
  have hv {v} (h : v ∈ Icc a b) :
      v ∈ Icc (x-c) (x+c) ∧ v ∈ Icc (x-r) (x+r) ∧ dist v x < e := by
    obtain ⟨hc₁,he₁⟩ := lt_min_iff.mp (mem_ball.mp (hi h))
    obtain ⟨hc₂,hr₂⟩ := lt_min_iff.mp hc₁
    rw [Real.dist_eq,abs_lt] at hc₂ hr₂
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,(lt_min_iff.mp he₁).1⟩
  have hf' := hf.comp (continuousOn_id.prodMk continuousOn_const)
    (show MapsTo (fun v => (v,z)) (Icc a b) _ from fun _ h => ⟨(hv h).1,hz⟩)
  have hg' := hg.comp (continuousOn_id.prodMk continuousOn_const)
    (show MapsTo (fun v => (v,y)) (Icc a b) _ from fun _ h => ⟨(hv h).2.1,hy⟩)
  apply mean_close hab
  · refine (((continuousOn_const (c := W x z - W u z)).mul hg').add hf').congr ?_
    intro v _
    exact sub_eq_iff_eq_add.mp (T.block_change (W u) (W x) y m v z)
  intro v h₀
  obtain ⟨hv₁,hv₂,hv₃⟩ := hv h₀
  have hx' : x ∈ Icc (x-c) (x+c) := ⟨by linarith,by linarith⟩
  have hb := he' (v,z) ⟨hv₁,hz⟩ (x,z) ⟨hx',hz⟩
    (by rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg])
  have ha := hK (v,y) ⟨hv₂,hy⟩
  rw [Real.norm_eq_abs] at ha
  refine (dist_triangle _ (T.block (W x) y m (v,z)) _).trans
    ((add_le_add ?_ hb.le).trans_eq (add_halves ε))
  rw [Real.dist_eq,T.block_change,abs_mul,← Real.dist_eq,dist_comm]
  exact (mul_le_mul hw'.le (ha.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hp.ne')

end Flows.Anosov.Relative
