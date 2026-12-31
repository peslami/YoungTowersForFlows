module

public import Flows.Anosov.Scales.ScalesTestLower
public import Flows.Anosov.RelativeMotion.RelativeNearWitness

/-! # Detecting a large circuit near the witness -/

@[expose] public section
open Set Metric Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {x δ z t p q c : ℝ} {h : Reference A V}

/-- Witness circuit.
Specify the two fixed intervals and the lower bound at nearby labels. -/
def WitnessCircuit (R : TestArc P) (h : Reference A V) (δ x z t p q c : ℝ) :=
  ∀ u > 0, ∀ B ≥ 0, ∀ H : ℝ, ∃ d > 0, ∀ a b : ℝ, a < b →
    Icc a b ⊆ ball x d → ∀ v ∈ Icc a b, ∀ n : ℕ,
    u ≤ (b-a) * A.un n (disk R.U.b (v,R.y)) → ∀ τ : ℝ, |τ| ≤ H →
    (∀ i : ℕ, i ≤ n → h.jac i (A.act τ (disk R.U.b (v,R.y))) ≤ B * exp (2*δ*i)) →
    let F := (A.coefficients R.U.b).time a b
    c*(b-a) ≤ |F z t| ∨ c*(b-a) ≤ |F p q|

/-- From a test to a circuit.
Apply the crossing construction before choosing one interval. -/
theorem circuit_of_lower (P : Parameters A) :
    ∃ σ > 0, ∀ (h : Reference A V) (δ : ℝ) (R : TestArc P), Icc R.a R.b ⊆ ball R.y σ →
      ∀ x ∈ R.I, ∀ z ∈ R.J, ∀ t ∈ R.J, z < t → ∀ p ∈ R.J, ∀ q ∈ R.J, p < q →
      ∀ c > 0, R.lower h δ x z t p q c → ∃ C > 0, WitnessCircuit R h δ x z t p q C := by
  obtain ⟨σ,hσ,hs⟩ := crossing_slice P
  refine ⟨σ,hσ,?_⟩
  intro h δ R hr x hx z hz t ht hzt p hp q hq hpq c hc hf
  obtain ⟨C,hC,hw⟩ := one_interval hzt hpq hc P.D
  refine ⟨C,hC,?_⟩
  intro u hu B hB H
  obtain ⟨l,hl,ε,hε,he⟩ := hs u hu
  obtain ⟨d,hd,hd'⟩ := hf l hl B hB H
  obtain ⟨e,he',hh⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (R.inner hx))
  refine ⟨min d (min e (ε/2)),lt_min hd (lt_min he' (half_pos hε)),?_⟩
  intro a b hab hi v hv n hn τ hτ hj
  have hi' := hi.trans (ball_subset_ball (min_le_right _ _))
  have hinner := hi'.trans ((ball_subset_ball (min_le_left _ _)).trans hh)
  have hlen : b-a < ε := by
    have hs := hi'.trans (ball_subset_ball (min_le_right _ _))
    have ha := hs (left_mem_Icc.mpr hab.le)
    have hb := hs (right_mem_Icc.mpr hab.le)
    rw [mem_ball,Real.dist_eq,abs_lt] at ha hb
    linarith
  have hs : R.J ⊆ Icc R.a R.b := R.inside.trans Ioo_subset_Icc_self
  obtain ⟨k,hk,S,F,hF,hI,hJ,hL⟩ := he R.U R.chart a b hab hlen hinner _ R.full _
    (hs R.label) hr v hv n hn
  have htest := hd' a b hab (hi.trans (ball_subset_ball (min_le_left _ _))) k S F hF
    (by rw [hI]; exact ordConnected_Icc) hI.ge hJ.ge hL v hv τ hτ (fun i hi => hj i (hi.trans hk))
  let Q : Band P k l := ⟨R.U,F,S,hF,a,b,R.a,R.b,hab,R.length,hI,hJ.ge,hinner,R.full,hL⟩
  exact hw (Q.weight (hs R.label)) (hs hz) (hs ht) (hs hp) (hs hq) _ _
    (sub_nonneg.mpr hab.le) htest

/-- For Lemma 14.1. Choice of intervals.
Use the nonzero test of the forward witness. -/
theorem witness_circuit (P : Parameters A) :
    ∃ σ > 0, ∀ (h : Reference A V),
      (∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0) →
      Continuous (divergence h) → ∀ δ : ℝ, 0 ≤ δ → P.q * exp (2*δ) < 1 →
      ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
      ∀ x, R.ForwardWitness h δ x →
      ∃ z ∈ R.J, ∃ t ∈ R.J, z < t ∧ ∃ p ∈ R.J, ∃ q ∈ R.J, p < q ∧
        ∃ c > 0, WitnessCircuit R h δ x z t p q c := by
  obtain ⟨σ,hσ,hs⟩ := P.near_witness (V := V)
  obtain ⟨e,he,hh⟩ := circuit_of_lower P (V := V)
  refine ⟨min σ e,lt_min hσ he,?_⟩
  intro g hd hc r hr hq R hR x hx
  obtain ⟨z,hz,t,ht,hzt,p,hp,q,hq',hpq,c,hc',hf⟩ :=
    hs g hd hc r hr hq R (hR.trans (ball_subset_ball (min_le_left _ _))) x hx
  exact ⟨z,hz,t,ht,hzt,p,hp,q,hq',hpq,
    hh g r R (hR.trans (ball_subset_ball (min_le_right _ _))) x hx.1 z hz t ht hzt p hp q hq'
      hpq c hc' hf⟩

end Flows.Anosov.Scales
