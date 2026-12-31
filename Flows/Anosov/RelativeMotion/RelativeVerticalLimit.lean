module

public import Flows.Anosov.RelativeMotion.RelativeBlockTail

/-! # The vertical difference quotient -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {x y l G : ℝ} {T : Chain A}
    {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Finite tail estimate.
Control every finite tail by the tail of the convergent series. -/
theorem finite_tail (hs : Summable j) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n ≥ m, K * (∑ i ∈ Finset.Ico m (n+1), j i) < ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hs.mul_left K).hasSum.tendsto_sum_nat.cauchySeq ε he
  filter_upwards [eventually_ge_atTop N] with m hm n hn
  have h := hN (n+1) (by omega) m hm
  rw [Real.dist_eq,← Finset.sum_range_add_sum_Ico _ (show m ≤ n+1 by omega),
    add_sub_cancel_left,← Finset.mul_sum] at h
  exact (le_abs_self _).trans_lt h

/-- Approximation by a fixed block.
Take the initial displacement small after choosing the block. -/
theorem ChainData.approx (h : ChainData P U T x y J w j G l)
    (hs : Summable (fun i => P.q^i * j i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ v in 𝓝[≠] (0:ℝ), ∀ z ∈ J,
      dist (removed U w y x (x+v) z / v) ((∫ u in x..x+v, T.block w y m (u,z)) / v) < ε := by
  filter_upwards [finite_tail hs (P.tail G l) he] with m hm
  filter_upwards [h.stops m,self_mem_nhdsWithin] with v hv hn
  have hn : v ≠ 0 := hn
  obtain ⟨n,h₁,R,hS,hi,hj,c,d,hI,hd,hw⟩ := hv
  have hx : x ∈ R.I := hi.ge left_mem_uIcc
  have hv : x+v ∈ R.I := hi.ge right_mem_uIcc
  have ho : OrdConnected R.I := by rw [hI]; exact ordConnected_Icc
  have ht := h.reference n R hS hx hj.ge
  intro z hz
  have h₂ := ht.tail_bound hw h₁.le ho hx hv hz (by rw [add_sub_cancel_left,hd])
  have heq : ∀ i, term (T.cut n) i = term (T.cut 0) i := T.prefix n 0
  simp only [heq,hd] at h₂
  rw [Real.dist_eq,← sub_div,abs_div,div_lt_iff₀ (abs_pos.mpr hn)]
  exact h₂.trans_lt (mul_lt_mul_of_pos_right (hm n h₁.le) (abs_pos.mpr hn))

/-- Vertical limit.
Combine the finite block average and the two uniform tail estimates. -/
theorem ChainData.vertical_limit (h : ChainData P U T x y J w j G l)
    (hs : Summable (fun i => P.q^i * j i)) :
    TendstoUniformlyOn (fun v z => removed U w y x (x+v) z / v)
      (T.series w x y) (𝓝[≠] 0) J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  have ht := Metric.tendstoUniformlyOn_iff.mp (h.series_limit hs).1 _ he
  obtain ⟨m,hm,ha⟩ := (ht.and (h.approx hs he)).exists
  obtain ⟨a,h₁,h₂⟩ := h.stops.near h.continuous h.stable h.compact m
  have hd := Metric.tendstoUniformlyOn_iff.mp (prefix_average h₁ h.compact h₂) _ he
  filter_upwards [hd,ha] with v hv hu z hz
  have hh := hu z hz
  rw [dist_comm] at hh
  exact (dist_triangle4 _ (T.block w y m (x,z)) ((∫ u in x..x+v, T.block w y m (u,z)) / v) _).trans_lt
    ((add_lt_add (add_lt_add (hm z hz) (hv z hz)) hh).trans_eq (by ring))

end Flows.Anosov.Relative
