module

public import Flows.Framework.Mixing.Correlation

/-! # Hölder approximation of the second observable -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E]
    {α β δ K L P d t : ℝ}
variable [MeasurableSpace M] {ψ : BorelFlow M} {μ : Measure M}
    {𝕜 : Type*} [RCLike 𝕜]

omit [MetricSpace M] [MeasurableSpace M] in
/-- Balanced correlation errors. Matching the
scale to the Lipschitz decay rate leaves the fraction β of that
rate. -/
theorem correlation_balance (K L P d t β : ℝ) :
    let δ := Real.exp (-d*t)
    2*K*(L * δ^β) + P * Real.exp (-d*t) * K * (L * δ^(β-1)) =
      (2+P) * Real.exp (-(β*d)*t) * K * L := by
  intro δ
  have hd : 0 < δ := Real.exp_pos _
  have he : Real.exp (-(β*d)*t) = δ ^ β := by
    unfold δ
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  rw [he,Real.rpow_sub_one hd.ne']
  change 2*K*(L * δ^β) + P * δ * K * (L * (δ^β / δ)) = _
  field_simp

/-- Real Hölder mixing from Lipschitz tests.
There is no time regularity assumption on the second test. -/
theorem CorrelationRate.holder [BorelSpace M] (h : CorrelationRate ψ μ ℝ α 1 P d)
    (hm : μ univ = 1) (hd : 0 < d) (ha : 0 < α) (hb : 0 < β) (hb' : β ≤ 1) :
    CorrelationRate ψ μ ℝ α β (2+P) (β*d) := by
  intro f g K L hf hg t ht
  let δ := Real.exp (-d*t)
  have hs : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ht)
  obtain ⟨hu,he⟩ := hg.approximate hb hb' (Real.exp_pos _) hs
  have he' (x : M) : ‖g x - envelope g (L * δ^(β-1)) x‖ ≤ L * δ^β := by
    rw [Real.norm_eq_abs]
    exact he x
  have herr := correlation_error ψ hm hf hg ha hb hu he' t
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add herr (h _ _ _ _ hf hu t ht)).trans_eq
    (correlation_balance K L P d t β))

end Flows.Framework
