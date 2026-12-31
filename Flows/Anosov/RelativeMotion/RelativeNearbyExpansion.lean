module

public import Flows.Anosov.RelativeMotion.RelativeNearbyLimit
public import Flows.Anosov.RelativeMotion.RelativeExpansion

/-! # Expansion along given passages -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative.Given
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V} {U : Box A} {P : Parameters A}
    {a b x y z t l l₀ l' B δ H G : ℝ} {T : Chain A}
    {I : Set ℝ} {W : ℝ → ℝ → ℝ} {j : ℕ → ℝ}

local notation "𝓕" => near P U h I (Icc a b) y l B δ H x

/-- Horizontal average.
Apply continuity of the horizontal coefficients. -/
theorem horizontal_mean (hx : x ∈ labels U) (hz : z ∈ labels U) (ht : t ∈ labels U) :
    Tendsto (fun Q => (∫ v in Q.a..Q.b, horizontal U v z - horizontal U v t) / (Q.b-Q.a))
      𝓕 (𝓝 (horizontal U x z - horizontal U x t)) := by
  have hu : (A.coefficients U.b).ContinuousCoefficients (labels U) (labels U) := by
    apply U.adapted.continuous_coefficients
    intro v hv
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    refine max_le (max_le hv.1 hv.2) ?_
    change dist (0:ℝ) 0 ≤ _
    rw [dist_self]
    linarith [U.pos]
  have hc (u : ℝ) (h : u ∈ labels U) : ContinuousOn (fun v => horizontal U v u) (labels U) :=
    (hu.first.comp (continuousOn_id.prodMk (continuousOn_const (c := u)))
      (fun _ hg => ⟨hg,h⟩)).neg
  have hf := (hc _ hz).sub (hc _ ht)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) _ (half_pos hε)
  refine eventually_iff.mpr ⟨d,hd,?_⟩
  intro Q hQ
  have hi := Q.inner.trans (inner_labels U)
  exact (mean_close Q.reached.order (hf.mono hi) (fun _ hv =>
    (hd' (hi hv) (hQ hv)).le)).trans_lt (half_lt_self hε)

/-- Relative lengths.
Pass to the integral of the limiting profile. -/
theorem lengths (hW : Limit P.s U I (Icc a b) y P.r P.D P.B P.q W) (hx : x ∈ I)
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun Q => ell (W Q.u) z t) 𝓕 (𝓝 (ell (W x) z t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < |t-z| + 1 := by positivity
  have hp := div_pos hε hd
  have hv : ∀ᶠ Q in 𝓕, ∀ v ∈ Icc a b, dist (W Q.u v) (W x v) < ε / (|t-z| + 1) :=
    label.eventually (hW.uniform _ hx _ hp)
  filter_upwards [hv] with Q hQ
  exact (ell_difference ordConnected_Icc hz ht (hW.continuous _ Q.domain)
    (hW.continuous _ hx) (fun v hv => (hQ v hv).le)).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hp).trans_eq (div_mul_cancel₀ _ hd.ne'))

/-- Expansion.
Combine the horizontal average and the integrated vertical limit. -/
theorem expansion (hc : ChainData P U T x y (Icc a b) (W x) j G l₀)
    (hs : Summable (fun i => P.q^i * j i)) (hn : Nearby P U T x (Icc a b) l l')
    (hW : Limit P.s U I (Icc a b) y P.r P.D P.B P.q W) (hx : x ∈ I)
    (he : P.q * exp (2*δ) < 1) (hx' : x ∈ labels U) (hj : Icc a b ⊆ labels U)
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun Q => ((A.coefficients U.b).time Q.a Q.b z t -
      ell (W Q.u) z t * (vertical U Q.b y - vertical U Q.a y)) / (Q.b-Q.a))
      𝓕 (𝓝 (T.linearPart U (W x) x y z t)) := by
  have hf := horizontal_mean (P := P) (h := h) (a := a) (b := b) (I := I)
    (y := y) (l := l) (δ := δ) (B := B) (H := H) hx' (hj hz) (hj ht)
  have hg := integrated (h := h) (B := B) (H := H) hc hs hn hW hx he hj ordConnected_Icc hz ht
  refine (hf.add hg).congr' ?_
  filter_upwards with Q
  have ha := inner_labels U (Q.inner (left_mem_Icc.mpr Q.reached.order.le))
  have hb := inner_labels U (Q.inner (right_mem_Icc.mpr Q.reached.order.le))
  rw [normalized_sides ha hb hj hz ht (hW.weight ordConnected_Icc Q.domain) y,add_div]
  rfl

end Flows.Anosov.Relative.Given
