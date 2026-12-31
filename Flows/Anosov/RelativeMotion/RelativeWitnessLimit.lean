module

public import Flows.Anosov.RelativeMotion.RelativeExtendedProfile
public import Flows.Anosov.RelativeMotion.RelativeCriterion

/-! # Testing a fixed witness -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V} {U : Passage.Box A} {P : Parameters A}
    {a b x y z t p q l l₀ l' B δ H G : ℝ} {T : Chain A}
    {W : ℝ → ℝ → ℝ} {j : ℕ → ℝ} {D : ℝ → ℝ → ℝ}

local notation "𝓕" => Given.near P U h (ball (0:ℝ) U.r) (Icc a b) y l B δ H x

/-- Chains with a specified derivative.
Use uniqueness to read off the limit of the test. -/
theorem ChainData.finite_test (hc : ChainData P U T x y (Icc a b) (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x (Icc a b) l l')
    (hW : Limit P.s U (ball (0:ℝ) U.r) (Icc a b) y P.r P.D P.B P.q W)
    (hx : x ∈ ball (0:ℝ) U.r) (hu : U ∈ P.s) (hj : Icc a b ⊆ labels U)
    (he : P.q * exp (2*δ) < 1) (hl : 0 < l) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) (hzt : z < t)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p < q)
    (hd : PowerLimit (Icc a b) P.α
      (fun v i k => project (W x) a b ((A.coefficients U.b).time x (x+v)) i k / v) D) :
    Tendsto (fun Q => test (rho Q.S.g Q.n y) ((A.coefficients U.b).time Q.a Q.b) z t p q /
      (Q.b-Q.a)) 𝓕 (𝓝 (test (W x) D z t p q)) := by
  have hw := hW.weight ordConnected_Icc hx
  have hab := hz.1.trans_lt (hzt.trans_le ht.2)
  have df := PowerLimit.projected (F := fun v => (A.coefficients U.b).time x (x+v))
    (c := fun v => vertical U (x+v) y - vertical U x y)
    (hc.expansion hs hu hx hj hw) hw hab P.interval (P.smaller.trans P.unit).le
  have hh := tendsto_nhds_unique (hd.test_limit hw hz ht hp hq hzt hpq)
    (df.test_limit hw hz ht hp hq hzt hpq)
  unfold test at hh
  rw [test_cancel (hw.positive hz ht hzt).ne' (hw.positive hp hq hpq).ne'] at hh
  rw [show test (W x) D z t p q = test (W x) (T.linearPart U (W x) x y) z t p q from hh]
  exact Given.finite_limit hc hs hn hW hx he (inner_labels _ hx) hj hz ht hzt hp hq hpq hl hδ hB

/-- Reference arc limit.
Retain the test intervals of the chosen witness. -/
theorem TestArc.finite_test {R : TestArc P}
    (hd : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0)
    (hc : Continuous (divergence h)) (hx : x ∈ R.I)
    (hf : improper A (signed (divergence h) δ true) (R.point x) ≠ ∞)
    (hs : Stops P R.U T x (Icc R.a R.b) l₀)
    (hn : Nearby P R.U T x (Icc R.a R.b) l l')
    (he : P.q * exp (2*δ) < 1) (hl : 0 < l) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (H : ℝ)
    (hz : z ∈ R.J) (ht : t ∈ R.J) (hzt : z < t)
    (hp : p ∈ R.J) (hq : q ∈ R.J) (hpq : p < q)
    (hD : PowerLimit (Icc R.a R.b) P.α
      (fun v i k => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) i k / v) D)
    (hT : test (R.W x) D z t p q ≠ 0) :
    ∃ d > 0, ∀ Q : Given P R.U h (ball (0:ℝ) R.U.r) (Icc R.a R.b) R.y l B δ H,
      Icc Q.a Q.b ⊆ ball x d →
      |test (R.W x) D z t p q| / 2 * (Q.b-Q.a) ≤
        |test (rho Q.S.g Q.n R.y) ((A.coefficients R.U.b).time Q.a Q.b) z t p q| := by
  have hj := R.inside.trans Ioo_subset_Icc_self
  have hy := hj R.label
  obtain ⟨W,hW,hw⟩ := hs.extend_profile R.profile hx R.chart R.full ordConnected_Icc hy (R.inner hx)
  let τ := R.s + R.U.toWindow.heights.u x R.y
  obtain ⟨G,_,hg⟩ := P.at_reference h |τ|
  let j := fun i : ℕ => h.jac i (R.point x)
  have hchain : ChainData P R.U T x R.y (Icc R.a R.b) (W x) j G l₀ := by
    refine ⟨hs,hy,isCompact_Icc,hW.continuous x (R.inner hx),?_⟩
    intro n S
    unfold j
    rw [R.point_eq]
    exact hg R.U _ _ R.y W hW hy x (R.inner hx) τ le_rfl n S (T.cut n)
  have hm := (jac_growth h hd hc hf).2 P.q ⟨P.positive.le,discount_le hδ he⟩
  rw [← hw] at hD
  have hv := hchain.finite_test (h := h) (H := H) hm hn hW (R.inner hx) R.chart
    (R.full.trans (inner_labels _)) he hl hδ hB (hj hz) (hj ht) hzt (hj hp) (hj hq) hpq hD
  rw [hw] at hv
  refine Given.eventually_iff.mp ?_
  filter_upwards [hv.abs.eventually_const_lt (half_lt_self (abs_pos.mpr hT))] with Q hQ
  have hpos := sub_pos.mpr Q.reached.order
  rw [abs_div,abs_of_pos hpos,lt_div_iff₀ hpos] at hQ
  exact hQ.le

end Flows.Anosov.Relative
