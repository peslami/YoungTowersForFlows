module

public import Flows.Anosov.Equilibrium.AppendixLinesTranslated
public import Flows.Anosov.Equilibrium.AppendixPlaqueFamily
public import Flows.Anosov.Sections.SectionHorizontal

/-! # Reading an unstable label on an arclength line -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits Normal Adapted Transverse
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}

/-- Short translation of the speed.
Use the integrated geometric potential for both bounds on the multiplier. -/
theorem short_multiplier (A : Flow M) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ p, k ≤ A.un t p ∧ A.un t p ≤ K := by
  obtain ⟨_,C,_,hc⟩ := potential_holder A
  refine ⟨exp (-(C*2)),exp (C*2),exp_pos _,exp_pos _,?_⟩
  intro t ht p
  have he := geometric_factor A p t
  have hb := (total_bound A (F := potential A) (B := C)
    (fun q => (Real.norm_eq_abs _).symm.trans_le (hc.bound q)) t p).trans
      (mul_le_mul_of_nonneg_left ht hc.nonneg)
  rw [logCost,mul_zero,sub_zero] at he
  rw [← inv_inv (A.un t p),← he,← exp_neg]
  rw [Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨neg_le_neg (abs_le.mp hb).2,neg_le.mp (abs_le.mp hb).1⟩

/-- Derivative bounds for a shifted line.
First translate by a fixed time, then differentiate the first chart label. -/
theorem UnitLine.read (h : D.UnitLine) (U : Passage.Box A) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ x, A.act t (D.point x) ∈ U.outerBox →
      ∃ v : ℝ, HasDerivAt (fun y => (U.b (A.act t (D.point y))).1.1) v x ∧
        l ≤ |v| ∧ |v| ≤ L := by
  obtain ⟨C,hC,g⟩ := compact_scale U.adapted U.compact_outer (fun _ hp => hp.1)
  obtain ⟨k,K,hk,hK,hb⟩ := short_multiplier A
  have hc := zero_lt_one.trans_le hC
  refine ⟨k/C,C*K,div_pos hk hc,mul_pos hc hK,?_⟩
  intro t ht x hx
  have hf := h.regular x _ (lt_add_one x)
  have hh := hf.transport t
  have hi := left_mem_Icc.mpr (lt_add_one x).le
  have hs : A.arcSpeed (A.act t ∘ D.point) x = A.un t (D.point x) := by
    rw [hf.speed_act t hi,h.speed,mul_one]
    rfl
  obtain ⟨hu,hl⟩ := g _ hx _ (hh.tangent x hi)
  obtain ⟨ha,hb'⟩ := hb t ht (D.point x)
  refine ⟨_,hh.label_deriv U.adapted hi hx.1,?_,?_⟩
  · rw [div_le_iff₀ hc,mul_comm]
    exact (ha.trans_eq hs.symm).trans hu
  exact hl.trans (mul_le_mul_of_nonneg_left (hs.trans_le hb') hc.le)

end Flows.Anosov.Flow.LeafDistance
