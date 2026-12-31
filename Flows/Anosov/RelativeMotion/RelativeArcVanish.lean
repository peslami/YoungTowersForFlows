module

public import Flows.Anosov.RelativeMotion.RelativeArcPrefix

/-! # Vanishing by approximation -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {h : Reference A V}
    {R : TestArc P} {x G l δ K z t : ℝ} {T : Chain A}

/-- Continuity of relative lengths.
Integrate a uniform bound on the weight difference. -/
theorem ell_tendsto {J : Set ℝ} (ho : OrdConnected J) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) J) (hg : ContinuousOn g J)
    (hh : TendstoUniformlyOn f g atTop J) (hz : z ∈ J) (ht : t ∈ J) :
    Tendsto (fun n => ell (f n) z t) atTop (𝓝 (ell g z t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < |t-z|+1 := by positivity
  have hp := div_pos hε hd
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh _ hp] with n hn
  exact (ell_difference ho hz ht (hf n) hg (fun v hv => (dist_comm _ _).le.trans
    (hn v hv).le)).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hp).trans_eq (div_mul_cancel₀ _ hd.ne'))

variable {u : ℕ → ℝ} {S : ℕ → Chain A}

/-- Normalized linear terms.
Pass to a fixed positive interval in the series limit. -/
theorem TestArc.AtLabel.normalized_limit (hx : R.AtLabel h x G l T)
    (hu : Tendsto u atTop (𝓝 x)) (hi : ∀ n, R.AtLabel h (u n) G l (S n))
    (ha : ∀ n, T.Agree (S n) n) (hk : ∀ n, R.control h δ x (u n) K n)
    (hz : z ∈ R.J) (ht : t ∈ R.J) (hzt : z < t) :
    Tendsto (fun n => (S n).linearPart R.U (R.W (u n)) (u n) R.y z t / ell (R.W (u n)) z t)
      atTop (𝓝 (T.linearPart R.U (R.W x) x R.y z t / ell (R.W x) z t)) := by
  have hv := hx.series_converges hu hi ha hk
  have hI := tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall (fun n => (hi n).inside)⟩
  have hs : R.J ⊆ Icc R.a R.b := R.inside.trans Ioo_subset_Icc_self
  have hw : TendstoUniformlyOn (fun n => R.W (u n)) (R.W x) atTop (Icc R.a R.b) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hI.eventually (R.profile.uniform x hx.inside ε hε)] with n hn v h
    exact (dist_comm _ _).trans_lt (hn v h)
  have hc : (A.coefficients R.U.b).ContinuousCoefficients R.I R.J :=
    R.U.adapted.continuous_coefficients (fun _ hh =>
      R.U.toWindow.disk_target ⟨subset_closure (R.inner hh.1),subset_closure (R.full (hs hh.2))⟩)
  have hh (v : ℝ) (h : v ∈ R.J) : ContinuousOn (fun z => horizontal R.U z v) R.I :=
    (hc.first.comp (continuousOn_id.prodMk (continuousOn_const (c := v)))
      (fun _ hg => ⟨hg,h⟩)).neg
  have h₁ := ((hh z hz).sub (hh t ht) x hx.inside).tendsto.comp hI
  have h₂ := ell_tendsto ordConnected_Icc
    (fun n => ((hi n).data.series_limit (hi n).summable).2)
    (hx.data.series_limit hx.summable).2 hv (hs hz) (hs ht)
  have h₃ := ell_tendsto ordConnected_Icc (fun n => R.profile.continuous _ (hi n).inside)
    hx.data.continuous hw (hs hz) (hs ht)
  exact (h₁.add h₂).div h₃ ((R.profile.weight ordConnected_Icc hx.inside).positive
    (hs hz) (hs ht) hzt).ne'

/-- Persistence of vanishing.
Take the difference of two normalized limits. -/
theorem TestArc.AtLabel.vanish (hx : R.AtLabel h x G l T)
    (hu : Tendsto u atTop (𝓝 x)) (hi : ∀ n, R.AtLabel h (u n) G l (S n))
    (ha : ∀ n, T.Agree (S n) n) (hk : ∀ n, R.control h δ x (u n) K n)
    (hw : ∀ v, ¬ R.ForwardWitness h δ v) :
    ¬ R.detected x (T.linearPart R.U (R.W x) x R.y) := by
  rintro ⟨z,hz,t,ht,hzt,p,hp,q,hq,hpq,he⟩
  have hh := (hx.normalized_limit hu hi ha hk hz ht hzt).sub
    (hx.normalized_limit hu hi ha hk hp hq hpq)
  have hn (n : ℕ) : test (R.W (u n)) ((S n).linearPart R.U (R.W (u n)) (u n) R.y) z t p q = 0 := by
    by_contra hh'
    exact hw _ ((R.witness_iff h (hi n).inside (hk n).2.1 (hi n).derivative).mpr
      ⟨z,hz,t,ht,hzt,p,hp,q,hq,hpq,hh'⟩)
  exact he (tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun n => (hn n).symm)))

end Flows.Anosov.Relative
