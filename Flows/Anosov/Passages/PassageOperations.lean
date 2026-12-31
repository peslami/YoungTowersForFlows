module

public import Flows.Anosov.Passages.PassageLocal

/-! # Calculus of local Hölder estimates -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed.Local
variable {p : ℝ × ℝ} {u v : ℝ × ℝ → ℝ} {η : ℝ}

/-- Sum.
Combine the two variation bounds by the triangle inequality. -/
theorem add (hu : Local η u p) (hv : Local η v p) : Local η (fun z => u z+v z) p := by
  obtain ⟨C,hC,h⟩ := hu.2
  obtain ⟨D,hD,k⟩ := hv.2
  refine ⟨hu.1.add hv.1,C+D,by positivity,?_⟩
  filter_upwards [h,k] with z hz hw
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

/-- Negation.
Keep the same variation bound under negation. -/
theorem neg (hu : Local η u p) : Local η (fun z => -u z) p := by
  obtain ⟨C,hC,h⟩ := hu.2
  refine ⟨hu.1.neg,C,hC,?_⟩
  filter_upwards [h] with z hz
  rwa [neg_sub_neg,abs_sub_comm]

/-- Difference.
Apply the sum rule after negation. -/
theorem sub (hu : Local η u p) (hv : Local η v p) : Local η (fun z => u z-v z) p :=
  hu.add hv.neg

/-- Product.
Use a bound for each factor in a common neighborhood. -/
theorem mul (hu : Local η u p) (hv : Local η v p) : Local η (fun z => u z*v z) p := by
  obtain ⟨C,hC,h⟩ := hu.2
  obtain ⟨D,hD,k⟩ := hv.2
  obtain ⟨K,hK,hk⟩ := hu.bound
  obtain ⟨L,hL,hl⟩ := hv.bound
  refine ⟨hu.1.mul hv.1,C*L+K*D,by positivity,?_⟩
  filter_upwards [h,k,continuousAt_snd hk,continuousAt_fst hl] with z hz hw ha hb
  rw [show u z.1*v z.1-u z.2*v z.2 =
    (u z.1-u z.2)*v z.1+u z.2*(v z.1-v z.2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_right_comm C,mul_assoc K]
  exact add_le_add (mul_le_mul hz hb (abs_nonneg _) (by positivity))
    (mul_le_mul ha hw (abs_nonneg _) hK)

/-- Reciprocal.
Use a positive lower bound on the absolute denominator nearby. -/
theorem inv (hu : Local η u p) (hn : u p ≠ 0) : Local η (fun z => (u z)⁻¹) p := by
  have hc := hu.1.inv₀ hn
  obtain ⟨C,hC,h⟩ := hu.2
  let K := |(u p)⁻¹|+1
  have hK : 0 < K := by unfold K; positivity
  have hb : ∀ᶠ z in 𝓝 p, u z ≠ 0 ∧ |(u z)⁻¹| ≤ K :=
    (hu.1.eventually_ne hn).and (hc.abs.eventually (ge_mem_nhds (show |(u p)⁻¹| < K by unfold K; linarith)))
  refine ⟨hc,K*K*C,by positivity,?_⟩
  filter_upwards [h,continuousAt_fst hb,continuousAt_snd hb] with z hz ha hb
  rw [show (u z.1)⁻¹-(u z.2)⁻¹ = (u z.1)⁻¹*(u z.2)⁻¹*(u z.2-u z.1) by
    have := ha.1
    have := hb.1
    field_simp]
  rw [abs_mul,abs_mul,abs_sub_comm,mul_assoc (K*K)]
  exact mul_le_mul (mul_le_mul ha.2 hb.2 (abs_nonneg _) hK.le) hz
    (abs_nonneg _) (by positivity)

/-- Quotient.
Apply the product rule to the reciprocal of the denominator. -/
theorem div (hu : Local η u p) (hv : Local η v p) (hn : v p ≠ 0) :
    Local η (fun z => u z/v z) p := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv hn)

end Flows.Anosov.Passage.Mixed.Local
