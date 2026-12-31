module

public import Flows.Framework.Cancellation.ShortMean
public import Flows.Framework.Replacement.ReplacementBounds

/-! # Uniform regularity for logarithmically many returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
variable {r A : ℝ}

/-- Hölder growth on the logarithmic scale.
Fix a positive exponent within the moment range. Absorb the
reciprocal entry width into the growth rate. -/
theorem short_holder (ht : T.ExponentialTail) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C (Real.exp (-q)) →
      ∀ x z p, let U := V.atUnstable (V.stableTransfer n v)
      WeightedHeight (fun s => U (x,p) s - U (z,p) s) a 0 (K*Real.exp (K*q)*dist x z ^ γ) := by
  obtain ⟨c,L,hc₀,hL,hm⟩ := V.stable_moments ht
  let a := c/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨B,hB,hv⟩ := V.short_variation hc ha.le hg hz
  let K := max B (L*a*D+1)
  have hk : L*a*D+1 ≤ K := le_max_right _ _
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  refine ⟨a,K,ha,hK,?_⟩
  intro q hq n hn v he x z p U
  have hu := hv he (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))
    n p x z (hm (2*a) (by positivity) (by unfold a; linarith) n x)
  have hf (w) : Measurable (U (w,p)) :=
    Measurable.of_uncurry_left (V.measurable_atUnstable (V.measurable_transfer he.measurable n))
  refine hu.relax ((hf x).sub (hf z)) le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hx : L*a*n+q ≤ K*q := by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ L*a by positivity),
      mul_le_mul_of_nonneg_right hk hq]
  rw [Real.exp_neg,div_inv_eq_mul,mul_left_comm,← Real.exp_add]
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le hK.le

/-- Uniform stable bounds.
Take the smaller weight exponent and the larger growth constant
for the values, derivatives and future differences. -/
theorem short_stable (ht : T.ExponentialTail) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q →
      ∀ {u w : Profile X Y} {Q : ℝ} {j : ℕ},
      EntryEstimates T (T.entry u w Q j) γ C (Real.exp (-q)) →
      V.StableBounds a K γ q (V.stableTransfer n (T.entry u w Q j)) := by
  obtain ⟨a,K,ha,hK,hl⟩ := V.short_line ht hc hd
  obtain ⟨b,L,hb,hL,hh⟩ := V.short_holder ht hc hd hg hz
  refine ⟨min a b,max K L,lt_min ha hb,hK.trans_le (le_max_left _ _),?_⟩
  intro q hq n hn u w Q j hv
  have hm := V.measurable_transfer hv.measurable n
  have hf (x y) : Measurable (V.atUnstable (V.stableTransfer n (T.entry u w Q j)) (x,y)) :=
    Measurable.of_uncurry_left (V.measurable_atUnstable hm)
  have he (A : ℝ) (hA : 0 ≤ A) (h : A ≤ max K L) :
      A*Real.exp (A*q) ≤ max K L*Real.exp (max K L*q) := by gcongr
  have hk := he K hK.le (le_max_left _ _)
  refine ⟨hm,fun x y => (hl q hq n hn hv x y).1.relax (hf x y) (min_le_left _ _) hk,
    ?_,fun x z y => (hh q hq n hn hv x z y).relax ((hf x y).sub (hf z y))
      (min_le_right _ _) (mul_le_mul_of_nonneg_right (he L hL.le (le_max_right _ _)) (by positivity))⟩
  intro x y
  obtain ⟨h,hs⟩ := (hl q hq n hn hv x y).2
  exact ⟨h,hs.relax (measurable_deriv _) (min_le_left _ _) hk⟩

end
end Flows.Framework.YoungStructure.Realization
