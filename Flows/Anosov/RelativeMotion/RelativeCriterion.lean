module

public import Flows.Anosov.RelativeMotion.RelativeWitness

/-! # Witnesses on a fixed chain -/

@[expose] public section
open Set Real Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {δ x : ℝ}

/-- Discount bound.
Compare the geometric factor with the reciprocal discount. -/
theorem discount_le {q : ℝ} (hd : 0 ≤ δ) (h : q * exp (2*δ) < 1) :
    q ≤ exp (-δ) := by
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos δ)]
  by_cases hq : 0 ≤ q
  · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : δ ≤ 2*δ)) hq).trans h.le
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (exp_pos _).le).trans zero_le_one

/-- One chain for all test intervals.
Choose the disk sequence before specifying the test intervals. -/
theorem Parameters.witness_chain (P : Parameters A) (h : Reference A V)
    (hd : ∀ p, DifferentiableAt ℝ (fun t => log (h.jac t p)) 0)
    (hc : Continuous (divergence h)) :
    ∃ σ > 0, ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
    ∀ x ∈ R.I, ∃ T : Chain A,
    let L := T.linearPart R.U (R.W x) x R.y
    let j := fun i : ℕ => h.jac i (R.point x)
    (Summable (fun i => P.q^i * j i) →
      PowerLimit (Icc R.a R.b) P.α
        (fun v z t => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
        (project (R.W x) R.a R.b L)) ∧
    ∀ δ : ℝ, 0 ≤ δ → P.q * exp (2*δ) < 1 →
      improper A (Visits.signed (divergence h) δ true) (R.point x) ≠ ∞ →
      (R.ForwardWitness h δ x ↔ R.detected x L) := by
  obtain ⟨σ,l,hσ,_,hs⟩ := P.stopped
  refine ⟨σ,hσ,?_⟩
  intro R hr x hx
  have hy := Ioo_subset_Icc_self (R.inside R.label)
  obtain ⟨T,hT⟩ := hs R.U R.chart x (R.inner hx) R.y (R.full hy)
  refine ⟨T,?_⟩
  intro L j
  let τ := R.s + R.U.toWindow.heights.u x R.y
  obtain ⟨G,_,hg⟩ := P.at_reference h |τ|
  have hw := R.profile.weight ordConnected_Icc hx
  have ht : ChainData P R.U T x R.y (Icc R.a R.b) (R.W x) j G l := by
    refine ⟨hT _ R.full hy hr,hy,isCompact_Icc,hw.continuous,?_⟩
    intro n S
    unfold j
    rw [R.point_eq]
    exact hg R.U R.I _ R.y R.W R.profile hy x hx τ le_rfl n S (T.cut n)
  have hp (hf : Summable (fun i => P.q^i * j i)) :=
    PowerLimit.projected (F := fun v => (A.coefficients R.U.b).time x (x+v))
      (c := fun v => vertical R.U (x+v) R.y - vertical R.U x R.y)
      (ht.expansion hf R.chart (R.inner hx) (R.full.trans (inner_labels R.U)) hw)
      hw R.length P.interval (P.smaller.trans P.unit).le
  refine ⟨hp,?_⟩
  intro δ hδ hq hf
  have hm := (jac_growth h hd hc hf).2 P.q ⟨P.positive.le,discount_le hδ hq⟩
  exact R.witness_iff h hx hf (hp hm)

end Flows.Anosov.Relative
