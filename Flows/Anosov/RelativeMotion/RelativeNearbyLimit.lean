module

public import Flows.Anosov.RelativeMotion.RelativeMoving
public import Flows.Anosov.RelativeMotion.RelativeStableIntegral

/-! # Convergence of normalized increments -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative.Given
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V} {U : Box A} {P : Parameters A}
    {x y z t l l₀ l' B δ H G : ℝ} {T : Chain A}
    {I J : Set ℝ} {W : ℝ → ℝ → ℝ} {j : ℕ → ℝ}

local notation "𝓕" => near P U h I J y l B δ H x

/-- Vertical limit.
Combine initial block continuity and the geometric remainder. -/
theorem vertical_limit (hc : ChainData P U T x y J (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x J l l')
    (hW : Limit P.s U I J y P.r P.D P.B P.q W) (hx : x ∈ I)
    (he : P.q * exp (2*δ) < 1) :
    TendstoUniformlyOn (fun Q z => removed U (W Q.u) y Q.a Q.b z / (Q.b-Q.a))
      (T.series (W x) x y) 𝓕 J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hr : 0 < ε/3 := by positivity
  have ht := Metric.tendstoUniformlyOn_iff.mp (hc.series_limit hs).1 _ hr
  obtain ⟨m,hm,e,he',ha⟩ := (ht.and (hn.approx h H hW hc.stable he hr B)).exists
  obtain ⟨d,hd,hd'⟩ := hc.stops.moving hc.stable hc.compact hx hW.uniform hc.continuous m hr
  have hsub : ∀ᶠ Q in 𝓕, Icc Q.a Q.b ⊆ ball x d :=
    eventually_iff.mpr ⟨d,hd,fun _ h => h⟩
  filter_upwards [hsub,small (P := P) (U := U) (h := h) (I := I) (J := J)
    (y := y) (l := l) (B := B) (δ := δ) (H := H) (x := x) he'] with Q hQ hv z hz
  have hh := ha Q.a hv.1 Q.b hv.2 Q.inner Q.n Q.R Q.S Q.tracks Q.reached Q.stable
    Q.u Q.inside Q.domain Q.τ Q.shift Q.growth z hz
  rw [dist_comm] at hh
  have hu := hd' Q.a Q.b Q.reached.order hQ Q.u Q.inside Q.domain z hz
  rw [dist_comm] at hu
  exact (dist_triangle4 _ (T.block (W x) y m (x,z))
    ((∫ v in Q.a..Q.b, T.block (W Q.u) y m (v,z)) / (Q.b-Q.a)) _).trans_lt
    ((add_lt_add (add_lt_add_of_lt_of_le (hm z hz) hu) hh).trans_eq (by ring))

/-- Integrated limit.
Integrate the uniform estimate over the stable interval. -/
theorem integrated (hc : ChainData P U T x y J (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x J l l')
    (hW : Limit P.s U I J y P.r P.D P.B P.q W) (hx : x ∈ I)
    (he : P.q * exp (2*δ) < 1) (hj : J ⊆ labels U) (ho : OrdConnected J)
    (hz : z ∈ J) (ht : t ∈ J) :
    Tendsto (fun Q => (∫ u in z..t, removed U (W Q.u) y Q.a Q.b u) / (Q.b-Q.a))
      𝓕 (𝓝 (∫ u in z..t, T.series (W x) x y u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < |t-z| + 1 := by positivity
  have hp := div_pos hε hd
  have hv := vertical_limit (h := h) (B := B) (H := H) hc hs hn hW hx he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv _ hp] with Q hQ
  have ha := inner_labels U (Q.inner (left_mem_Icc.mpr Q.reached.order.le))
  have hb := inner_labels U (Q.inner (right_mem_Icc.mpr Q.reached.order.le))
  have hm := ho.uIcc_subset hz ht
  have hi : IntervalIntegrable (removed U (W Q.u) y Q.a Q.b) volume z t :=
    (((sides U).vertical _ hb _ (hj hz) _ (hj ht)).neg.sub
      ((sides U).vertical _ ha _ (hj hz) _ (hj ht)).neg).sub
      (((hW.continuous Q.u Q.domain).mono hm).intervalIntegrable.mul_const _)
  have hg := ((hc.series_limit hs).2.mono hm).intervalIntegrable (μ := volume)
  rw [dist_eq_norm,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (hi.div_const _) hg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/(|t-z|+1)) ?_).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hp).trans_eq (div_mul_cancel₀ _ hd.ne'))
  intro u hu
  rw [← dist_eq_norm,dist_comm]
  exact (hQ u (hm (uIoc_subset_uIcc hu))).le

end Flows.Anosov.Relative.Given
