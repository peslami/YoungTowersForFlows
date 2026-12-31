module

public import Flows.Anosov.RelativeMotion.RelativeArcApproach
public import Flows.Anosov.RelativeMotion.RelativeMoving
public import Flows.Anosov.RelativeMotion.RelativeExtend

/-! # Convergence along the chosen labels -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {h : Reference A V}
    {R : TestArc P} {x G l δ K : ℝ} {T : Chain A}

/-- Series remainder.
Sum the geometric majorant after the initial block. -/
theorem TestArc.AtLabel.rest (hx : R.AtLabel h x G l T)
    (m : ℕ) (z : ℝ) (hz : z ∈ Icc R.a R.b) :
    dist (T.block (R.W x) R.y m (x,z)) (T.series (R.W x) x R.y z) ≤
      P.termBound G * ∑' i : ℕ, P.q^(i+m) * h.jac (↑(i+m:ℕ)) (R.point x) := by
  let f := fun i => T.adjusted (R.W x) R.y i x z
  let g := fun i : ℕ => P.q^i * h.jac i (R.point x)
  have hs : Summable (fun i => P.termBound G * g i) := hx.summable.mul_left _
  have hf : Summable f := .of_norm_bounded hs (fun i => hx.data.term_bound i z hz)
  have he := hf.sum_add_tsum_nat_add m
  change dist (∑ i ∈ Finset.range m, f i) (∑' i, f i) ≤
    P.termBound G * ∑' i, g (i+m)
  rw [← he,dist_comm,dist_eq_norm,add_sub_cancel_left,← tsum_mul_left]
  have hs' := (summable_nat_add_iff m).2 hs
  exact tsum_of_norm_bounded hs'.hasSum (fun i => hx.data.term_bound (i+m) z hz)

/-- Continuity of an initial block.
Retain the disks for a fixed number of flights. -/
theorem TestArc.AtLabel.prefix {u : ℕ → ℝ} {S : ℕ → Chain A}
    (hx : R.AtLabel h x G l T) (hu : Tendsto u atTop (𝓝 x)) (hi : ∀ n, u n ∈ R.I)
    (ha : ∀ n, T.Agree (S n) n) (m : ℕ) :
    TendstoUniformlyOn (fun n z => (S n).block (R.W (u n)) R.y m (u n,z))
      (fun z => T.block (R.W x) R.y m (x,z)) atTop (Icc R.a R.b) := by
  have ht := hx.data
  obtain ⟨c,hc,hf⟩ := ht.stops.near ht.continuous ht.stable ht.compact m
  obtain ⟨r,hr,hg⟩ := ht.stops.near (w := fun _ => 0) continuousOn_const ht.stable ht.compact m
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod ht.compact).exists_bound_of_continuousOn hg
  have hxu : Tendsto u atTop (𝓝[R.I] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hi)
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod ht.compact).uniformContinuousOn_of_continuous hf) _ (half_pos hε)
  have hp : 0 < |B|+1 := by positivity
  have hw := R.profile.uniform x hx.inside _ (div_pos (half_pos hε) hp)
  have hx' : x ∈ Icc (x-c) (x+c) := ⟨by linarith,by linarith⟩
  filter_upwards [eventually_ge_atTop m,hu (Icc_mem_nhds (sub_lt_self x hc) (lt_add_of_pos_right x hc)),
    hu (Icc_mem_nhds (sub_lt_self x hr) (lt_add_of_pos_right x hr)),hu (ball_mem_nhds x hd),
    hxu hw] with n hn hn₁ hn₂ hn₃ hn₄ z hz
  have ht' : T.Agree (S n) m := ⟨fun i h => (ha n).boxes i (h.trans hn),
    fun i h => (ha n).centers i (h.trans_le hn)⟩
  rw [← ht'.block_eq,dist_comm]
  have h₁ := hd' (u n,z) ⟨hn₁,hz⟩ (x,z) ⟨hx',hz⟩
    (by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]; exact hn₃)
  have h₂ := hB (u n,R.y) ⟨hn₂,ht.stable⟩
  rw [Real.norm_eq_abs] at h₂
  have h₃ := hn₄ z hz
  refine (dist_triangle _ (T.block (R.W x) R.y m (u n,z)) _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ h₁).trans_eq (add_halves ε))
  rw [Real.dist_eq,T.block_change,abs_mul,← Real.dist_eq,dist_comm]
  exact (mul_le_mul h₃.le (h₂.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (abs_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hp.ne')

/-- Uniform series limit.
Control both tails and then use continuity of the common block. -/
theorem TestArc.AtLabel.series_converges {u : ℕ → ℝ} {S : ℕ → Chain A}
    (hx : R.AtLabel h x G l T) (hu : Tendsto u atTop (𝓝 x))
    (hi : ∀ n, R.AtLabel h (u n) G l (S n))
    (ha : ∀ n, T.Agree (S n) n) (hk : ∀ n, R.control h δ x (u n) K n) :
    TendstoUniformlyOn (fun n => (S n).series (R.W (u n)) (u n) R.y)
      (T.series (R.W x) x R.y) atTop (Icc R.a R.b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have h₀ : 0 < ε/3 := by positivity
  have ht := tendsto_sum_nat_add (fun i : ℕ => P.q^i * h.jac i (R.point x))
  have hw := (ht.const_mul (P.termBound G)).eventually (gt_mem_nhds (by simp only [mul_zero]; exact h₀))
  have hv := ((ht.const_mul K).const_mul (P.termBound G)).eventually (gt_mem_nhds (by simp only [mul_zero]; exact h₀))
  obtain ⟨m,hm,hv'⟩ := (hw.and hv).exists
  have hp := Metric.tendstoUniformlyOn_iff.mp
    (hx.prefix hu (fun n => (hi n).inside) ha m) _ h₀
  filter_upwards [eventually_ge_atTop m,hp] with n hn hh z hz
  have h₁ := (hx.rest m z hz).trans_lt hm
  have hB : 0 ≤ P.termBound G := zero_le_one.trans (le_max_right _ _)
  have h₂ := ((hi n).rest m z hz).trans_lt
    ((mul_le_mul_of_nonneg_left ((hk n).2.2 m hn) hB).trans_lt hv')
  have h₃ := hh z hz
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (T.block (R.W x) R.y m (x,z))
    ((S n).block (R.W (u n)) R.y m (u n,z)) _).trans_lt (by linarith)

end Flows.Anosov.Relative
