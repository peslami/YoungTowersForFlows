module

public import Flows.Anosov.Visits.VisitsBackward

/-! # Past visits on a strong unstable plaque -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
open Flow
variable [MeasurableSpace M] [BorelSpace M] {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ}
    {η C H ν T : ℝ} {p q : M}

/-- Comparison at a common endpoint time.
Express the initial points by a backward shift. -/
theorem Cutoff.past (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p q : M, improper A F p ≠ ∞ → improper A F q ≠ ∞ →
      ∀ T : ℝ, (∀ s ∈ Icc 0 T, dist (A.act (-s) p) (A.act (-s) q) ≤ C*exp (-ν*s)) →
      ∀ u ∈ Icc 0 T, total A (visits A F χ φ) u (A.act (-T) p) -
        total A (visits A F χ φ) u (A.act (-T) q) ≤ loss A F D q := by
  let a := H*C^η*(ν*η)⁻¹
  let b := B + B*C^η*(ν*η)⁻¹
  have hH := hh.nonneg
  have hB := hF.nonneg
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨a + K*(b+1),by positivity,?_⟩
  intro p q hp hq T hd u hu
  have hs (s : ℝ) (hs : s ∈ Icc 0 T) :
      dist (A.act s (A.act (-T) p)) (A.act s (A.act (-T) q)) ≤ C*exp (-ν*(T-s)) := by
    rw [A.add,A.add,show s + -T = -(T-s) by ring]
    exact hd _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hf := finite_shift A (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) (-T)
  refine (h.backward hχ hh hF he ((hf p).mpr hp) ((hf q).mpr hq) hu.1 hu.2 hC hν hs).trans ?_
  rw [A.add,add_neg_cancel,A.zero,loss,add_right_comm B]
  change a + K*(b + log⁺ (improper A F q).toReal) ≤ _
  have hz : 0 ≤ log⁺ (improper A F q).toReal := posLog_nonneg
  linarith only [mul_nonneg (add_nonneg ha (mul_nonneg K.coe_nonneg hb)) hz,K.coe_nonneg]

/-- Uniform past comparison.
Use the uniform rate of contraction on strong unstable plaques. -/
theorem Cutoff.unstable (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Chart M) (v w : ℝ × ℝ) (a : ℝ),
      A.Adapted b → Plante.ShortLift A b v w a → w.2 = v.2 →
      let p := b.symm (v,a)
      let q := b.symm (w,A.advance b v w a)
      improper A F p ≠ ∞ → improper A F q ≠ ∞ → ∀ T : ℝ, ∀ u ∈ Icc 0 T,
        total A (visits A F χ φ) u (A.act (-T) p) -
        total A (visits A F χ φ) u (A.act (-T) q) ≤ loss A F D q := by
  obtain ⟨C,ν,hC,hν,hc⟩ := Plante.rates A
  obtain ⟨D,hD,hd⟩ := h.past hχ A hh hF he hC.le hν
  refine ⟨D,hD,?_⟩
  intro b v w a hb hl hw p q hp hq T
  exact hd p q hp hq T (fun s hs => hl.unstable hb (hc s hs.1).2 hw)


end Flows.Anosov.Visits
