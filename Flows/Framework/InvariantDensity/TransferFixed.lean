module

public import Flows.Framework.InvariantDensity.TransferLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Fixed point of the transfer operator

Transferring a finite mean replaces the initial term by the next
iterate. The resulting error tends to zero uniformly. At each
future the summable bound permits passage to the limit in the series.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}
namespace ReferenceLaw
variable [Countable ι]
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
include g d

/-- Boundary terms. All interior iterates cancel
when the transferred mean is compared to the original one. -/
theorem mean_difference (n : ℕ) (x : X) :
    transfer B q (transferMean B q n) x - transferMean B q n x =
      ((n+1 : ℕ) : ℝ)⁻¹ * ((transfer B q)^[n+1] (fun _ => 1) x - 1) := by
  let u := fun j => (transfer B q)^[j] (fun _ => 1)
  let a := ((n+1 : ℕ) : ℝ)⁻¹
  let t := fun j i => q i x * u j (B.inverse i x)
  have hs (j : ℕ) : Summable (t j) := g.summable_transfer d (g.iterates d j).pos
    (fun y => (g.iterate_bounds d j y).2) x
  have he (j : ℕ) : (∑' i, t j i) = u (j+1) x := by
    unfold u
    rw [iterate_succ_apply']
    rfl
  have hm (i : ι) : q i x * transferMean B q n (B.inverse i x) =
      a * ∑ j ∈ Finset.range (n+1), t j i := by
    rw [transferMean,mul_left_comm,Finset.mul_sum (Finset.range _) _ (q i x)]
  change (∑' i, q i x * transferMean B q n (B.inverse i x)) -
    a * (∑ j ∈ Finset.range (n+1), u j x) = a * (u (n+1) x - 1)
  simp_rw [hm]
  rw [tsum_mul_left,Summable.tsum_finsetSum (f := t) (fun j _ => hs j)]
  simp_rw [he]
  have hw : u 0 x = 1 := rfl
  rw [Finset.sum_range_succ (fun j => u (j+1) x),Finset.sum_range_succ' (fun j => u j x),hw]
  ring

/-- Vanishing error. The numerator of the boundary
term is bounded independently of the length. -/
theorem difference_limit (x : X) :
    Tendsto (fun n => transfer B q (transferMean B q n) x - transferMean B q n x)
      atTop (𝓝 0) := by
  let L := Real.exp (distortionBound lam ζ C)
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he (c : ℝ) : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * c) atTop (𝓝 0) := by
    simpa using ht.mul_const c
  simp_rw [g.mean_difference d]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (he (-1)) (he (L-1))
    (fun n => mul_le_mul_of_nonneg_left (by linarith [(g.iterates d (n+1)).pos x])
      (by positivity))
    (fun n => mul_le_mul_of_nonneg_left (sub_le_sub (g.iterate_bounds d (n+1) x).2 le_rfl)
      (by positivity))

/-- Invariant density. The subsequential limit
satisfies the transfer equation everywhere and has integral one. -/
theorem fixed_density [TopologicalSpace.SeparableSpace X] :
    ∃ h : X → ℝ, RegularDensity μ h ζ (distortionBound lam ζ C) ∧ transfer B q h = h := by
  obtain ⟨φ,hφ,h,hreg,ht⟩ := g.subsequence d
  refine ⟨h,hreg,funext fun x => ?_⟩
  have ha : Tendsto (fun n => transfer B q (transferMean B q (φ n)) x) atTop (𝓝 (h x)) := by
    have he := ((g.difference_limit d x).comp hφ.tendsto_atTop).add (ht x)
    simpa only [comp_apply,sub_add_cancel,zero_add] using he
  apply tendsto_nhds_unique _ ha
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n i => q i x * transferMean B q (φ n) (B.inverse i x))
    (g := fun i => q i x * h (B.inverse i x))
    ((g.summable_weights d x).mul_right (Real.exp (distortionBound lam ζ C)))
    (fun i => (ht _).const_mul _) (Eventually.of_forall fun n i => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (d.positive i x) ((g.means d (φ n)).pos _))]
  exact mul_le_mul_of_nonneg_left (g.mean_bounds d _ _).2 (d.positive i x).le

end ReferenceLaw
end Flows.Framework
