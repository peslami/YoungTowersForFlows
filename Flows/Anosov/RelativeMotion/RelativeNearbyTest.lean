module

public import Flows.Anosov.RelativeMotion.RelativeDenominator
public import Flows.Anosov.RelativeMotion.RelativeNearbyExpansion

/-! # Limits of two-interval tests -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative.Given
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V} {U : Box A} {P : Parameters A}
    {a b x y z t p q l l₀ l' B δ H G : ℝ} {T : Chain A}
    {I : Set ℝ} {W : ℝ → ℝ → ℝ} {j : ℕ → ℝ}

local notation "𝓕" => near P U h I (Icc a b) y l B δ H x

/-- Common term cancellation.
Subtract the two quotients before taking limits. -/
theorem cancel {C D u v w r : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (C-u*r) / w / u - (D-v*r) / w / v = (C/u-D/v) / w := by
  rw [div_right_comm (C-u*r),div_right_comm (D-v*r),sub_div _ _ u,sub_div _ _ v,
    mul_div_cancel_left₀ _ hu,mul_div_cancel_left₀ _ hv,← sub_div,sub_sub_sub_cancel_right]

/-- Test limit.
Use positive relative lengths at the witness. -/
theorem test_limit (hc : ChainData P U T x y (Icc a b) (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x (Icc a b) l l')
    (hW : Limit P.s U I (Icc a b) y P.r P.D P.B P.q W) (hx : x ∈ I)
    (he : P.q * exp (2*δ) < 1) (hx' : x ∈ labels U) (hj : Icc a b ⊆ labels U)
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) (hzt : z < t)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p < q) :
    Tendsto (fun Q => test (W Q.u) ((A.coefficients U.b).time Q.a Q.b) z t p q / (Q.b-Q.a))
      𝓕 (𝓝 (test (W x) (T.linearPart U (W x) x y) z t p q)) := by
  have hw := hW.weight ordConnected_Icc hx
  have hu := (expansion (h := h) (B := B) (H := H) hc hs hn hW hx he hx' hj hz ht).div
    (lengths hW hx hz ht) (hw.positive hz ht hzt).ne'
  have hv := (expansion (h := h) (B := B) (H := H) hc hs hn hW hx he hx' hj hp hq).div
    (lengths hW hx hp hq) (hw.positive hp hq hpq).ne'
  refine (hu.sub hv).congr' ?_
  filter_upwards with Q
  have hw' := hW.weight ordConnected_Icc Q.domain
  exact cancel (hw'.positive hz ht hzt).ne' (hw'.positive hp hq hpq).ne'

/-- Finite test limit.
Replace limiting weights by the finite passage weights. -/
theorem finite_limit (hc : ChainData P U T x y (Icc a b) (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x (Icc a b) l l')
    (hW : Limit P.s U I (Icc a b) y P.r P.D P.B P.q W) (hx : x ∈ I)
    (he : P.q * exp (2*δ) < 1) (hx' : x ∈ labels U) (hj : Icc a b ⊆ labels U)
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) (hzt : z < t)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p < q)
    (hl : 0 < l) (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    Tendsto (fun Q => test (rho Q.S.g Q.n y) ((A.coefficients U.b).time Q.a Q.b) z t p q /
      (Q.b-Q.a)) 𝓕 (𝓝 (test (W x) (T.linearPart U (W x) x y) z t p q)) := by
  obtain ⟨D,_,hd⟩ := P.at_reference h H
  have hf := test_limit (h := h) (B := B) (H := H) hc hs hn hW hx he hx' hj hz ht hzt hp hq hpq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have half := half_pos hε
  have ho := hz.1.trans_lt (hzt.trans_le ht.2)
  have hg := P.test_error D hl hδ he hB ho hz ht hzt hp hq hpq half
  have ht' := long (h := h) (I := I) (y := y) (B := B) (δ := δ) (H := H) hn
  filter_upwards [Metric.tendsto_nhds.mp hf _ half,ht'.eventually hg] with Q hQ hg'
  have ha := hd U I _ y W hW hc.stable Q.u Q.domain Q.τ Q.shift Q.n Q.R Q.S Q.tracks
    (Q.reached.inside Q.inside) Q.stable
  have hh := hg' U Q.R Q.S Q.a Q.b Q.u y _ _ ha (hW.weight ordConnected_Icc Q.domain)
    Q.reached Q.interval Q.growth
  refine (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ hQ).trans_eq (add_halves ε))
  have hw := sub_pos.mpr Q.reached.order
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact hh

end Flows.Anosov.Relative.Given
