module

public import Flows.Anosov.Scales.ScalesOneEnd

/-! # One-sided bounds from a forward witness -/

@[expose] public section
open Set Metric Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {V : Volume M} {I Z : Set ℝ}
    {a b c d p q x y η : ℝ}

/-- Undiscounted sum.
Use the finite integral to control all partial sums. -/
theorem zero_sum (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ L ≥ 0, ∀ z : M, improper A (Visits.signed (divergence h) 0 true) z ≤ ENNReal.ofReal B →
    ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), h.jac i z) ≤ L := by
  let := A.compact
  obtain ⟨ha,hc⟩ := divergence_regular h hd
  let F := Visits.signed (divergence h) 0 true
  have hf : Continuous F := hc.continuous.sub continuous_const
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have h₀ (z : M) : |F z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z (mem_univ z)
  refine ⟨exp C * B,by positivity,?_⟩
  intro z hz n
  obtain ⟨hs,ht⟩ := jac_series h ha hc.continuous (δ := 0) h₀
    (hz.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [neg_zero,zero_mul,exp_zero,one_mul] at hs ht
  refine (hs.sum_le_tsum (Finset.range _) (fun i _ => (h.jac_pos i z).le)).trans (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
    (ENNReal.toReal_ofReal hB)) (exp_pos _).le

/-- Bounds on short stable intervals.
Combine the unprojected estimate with transport of the witness. -/
theorem one_end_of_carries (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hf : Carries P h 0) :
    ∃ σ > 0, ∀ U ∈ P.s, ∀ I Z : Set ℝ, I ⊆ ball (0:ℝ) U.r →
      ∀ c d p q : ℝ, c < d → p < q → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc p q ⊆ Icc c d → d-c < σ → ∀ B ≥ 0, ∀ T : ℝ,
      (∀ x ∈ Z, ∃ y ∈ Icc c d, ∃ τ : ℝ, |τ| ≤ T ∧
        improper A (Visits.signed (divergence h) 0 true) (A.act τ (disk U.b (x,y))) ≤
          ENNReal.ofReal B) → OneEnd U I Z c d p q P.α := by
  obtain ⟨σ,l,ε,hσ,hl,hε,hs⟩ := short_band P
  refine ⟨σ,hσ,?_⟩
  intro U hu I Z hi c d p q hcd hpq hj hk hlen B hB T hZ
  obtain ⟨D,hD,hg⟩ := zero_sum h hd hB
  obtain ⟨K,hK,hb⟩ := Band.unprojected P h T hl hD
  obtain ⟨L,hL,e,he,hc⟩ := hf l D T l hl (q-p) (sub_pos.mpr hpq)
  refine ⟨L,hL,K,hK,min ε e,lt_min hε he,?_⟩
  rintro a b hab ha ⟨x,hx,hx'⟩ hw
  obtain ⟨y,hy,τ,hτ,hv⟩ := hZ x hx'
  obtain ⟨n,Q,rfl,rfl,rfl,rfl,rfl⟩ := hs U hu a b c d hab hcd (ha.trans hi) hj
    (lt_min_iff.mp hw).1 hlen
  have hG := hg _ hv n
  have hh : Q.forward h D 0 T := by
    refine ⟨x,hx,y,hy,τ,hτ,?_⟩
    intro i hi
    rw [mul_zero,zero_mul,exp_zero,mul_one]
    exact (Finset.single_le_sum (f := fun j : ℕ => h.jac j (A.act τ (disk Q.U.b (x,y))))
      (fun j _ => (h.jac_pos _ _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans hG
  have h₁ := hc n Q hh Q.a Q.b p q hab Subset.rfl (lt_min_iff.mp hw).2 hk le_rfl Q.reached
  unfold Band.detects at h₁
  rw [abs_of_pos (sub_pos.mpr hab)] at h₁
  exact ⟨h₁,hb n Q x hx y hy τ hτ hG Q.a (left_mem_Icc.mpr hab.le) Q.b
    (right_mem_Icc.mpr hab.le)⟩

end Flows.Anosov.Scales
