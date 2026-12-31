module

public import ErgodicTheory.Spectral.CommonDelay
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # A common delay for two families with finite approximations

Choose both finite sets before choosing the delay. The error
from replacing either observable is uniform in elapsed time. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Framework.TimeMeans
variable {I J X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ : BorelFlow X} {hp : ∀ t, MeasurePreserving (ψ.act t) μ μ}
    {f g u v : X → ℝ} {A B ε : ℝ}

/-- Finite approximations in the second norm.
For a family of square integrable functions the centers are
chosen from the same family. -/
def HasL2Nets (μ : Measure X) (F : I → X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S : Set I, S.Finite ∧ ∀ i, ∃ k ∈ S, lpNorm (F i - F k) 2 μ ≤ δ

/-- Correlation bound at a fixed delay.
Cauchy–Schwarz gives a product of the two second norms.
Invariance removes the time translation from the second norm. -/
theorem delay_pair_le (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (D : ℝ) :
    |∫ x, f x * g (ψ.act D x) ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have ht := hg.comp_measurePreserving (hp D)
  have he : (∫ x, f x * g (ψ.act D x) ∂μ) = ⟪hf.toLp f,ht.toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,ht.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy]
    rfl
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (hp D)]
  rfl

/-- Changing both observables.
In the first difference hold the final observable fixed.
In the second difference hold the initial center fixed. -/
theorem delay_pair_error (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ)
    (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hv : MemLp v 2 μ)
    (D : ℝ) :
    |(∫ x, f x * g (ψ.act D x) ∂μ) - ∫ x, u x * v (ψ.act D x) ∂μ| ≤
      lpNorm (f-u) 2 μ * lpNorm g 2 μ + lpNorm u 2 μ * lpNorm (g-v) 2 μ := by
  have hi : Integrable (fun x => f x * g (ψ.act D x)) μ :=
    hf.integrable_mul (hg.comp_measurePreserving (hp D))
  have hj : Integrable (fun x => u x * g (ψ.act D x)) μ :=
    hu.integrable_mul (hg.comp_measurePreserving (hp D))
  have hk : Integrable (fun x => u x * v (ψ.act D x)) μ :=
    hu.integrable_mul (hv.comp_measurePreserving (hp D))
  refine (abs_sub_le _ (∫ x, u x * g (ψ.act D x) ∂μ) _).trans ?_
  rw [← integral_sub hi hj,← integral_sub hj hk]
  simp only [← sub_mul,← mul_sub]
  exact add_le_add (delay_pair_le hp (hf.sub hu) hg D) (delay_pair_le hp hu (hg.sub hv) D)

/-- One delay for two approximable families.
Each member of the initial family has integral zero. The
second family may include tests from every candidate delay,
so the final test may be chosen after fixing the delay. -/
theorem common_delay_nets [IsFiniteMeasure μ]
    (hc : ContinuousAction hp) (he : ψ.EigenConstants μ hp) (hμ : μ univ = 1)
    (F : I → X → ℝ) (G : J → X → ℝ)
    (hf : ∀ i, MemLp (F i) 2 μ) (hg : ∀ j, MemLp (G j) 2 μ)
    (h₀ : ∀ i, (∫ x, F i x ∂μ) = 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ i, lpNorm (F i) 2 μ ≤ A) (hv : ∀ j, lpNorm (G j) 2 μ ≤ B)
    (hF : HasL2Nets μ F) (hG : HasL2Nets μ G) (D₀ : ℝ) (hε : 0 < ε) :
    ∃ D, D₀ ≤ D ∧ ∀ i j, |∫ x, F i x * G j (ψ.act D x) ∂μ| ≤ ε := by
  let δ := ε / (1+B+A)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hS,h₁⟩ := hF δ hd
  obtain ⟨U,hU,h₂⟩ := hG δ hd
  let _ := hS.to_subtype
  let _ := hU.to_subtype
  obtain ⟨D,hD,hs⟩ := common_delay_memLp hc he hμ
    (fun i : S => F i.val) (fun j : U => G j.val)
    (fun i => hf i.val) (fun j => hg j.val) (fun i => h₀ i.val) D₀ hd
  refine ⟨D,hD,fun i j => ?_⟩
  obtain ⟨k,hk,hik⟩ := h₁ i
  obtain ⟨l,hl,hjl⟩ := h₂ j
  have hb := (delay_pair_error hp (hf i) (hf k) (hg j) (hg l) D).trans
    (add_le_add (mul_le_mul hik (hv j) lpNorm_nonneg hd.le)
      (mul_le_mul (hu k) hjl lpNorm_nonneg hA))
  have htri (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  refine (htri _ (∫ x, F k x * G l (ψ.act D x) ∂μ)).trans ?_
  refine (add_le_add hb (hs ⟨k,hk⟩ ⟨l,hl⟩)).trans_eq ?_
  rw [show δ * B + A * δ + δ = δ * (1+B+A) by ring]
  exact div_mul_cancel₀ _ (by positivity)

/-- Finite centers from total boundedness.
Choose centers in the image in the square integral space and
lift the finite set of centers back to the original indices. -/
theorem HasL2Nets.of_totallyBounded {F : I → X → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (ht : TotallyBounded (range fun i => (hf i).toLp (F i))) : HasL2Nets μ F := by
  intro δ hδ
  let u := fun i => (hf i).toLp (F i)
  obtain ⟨A,ha,hA,hcover⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  have hsub : A ⊆ u '' univ := by rw [image_univ]; exact ha
  obtain ⟨S,_,hS,hs⟩ := hA.exists_subset_finite_image_eq hsub
  refine ⟨S,hS,fun i => ?_⟩
  obtain ⟨x,hx,hi⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  rw [← hs] at hx
  obtain ⟨k,hk,rfl⟩ := hx
  refine ⟨k,hk,?_⟩
  have hle : dist (u i) (u k) ≤ δ := (Metric.mem_ball.mp hi).le
  unfold u at hle
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm] at hle
  exact hle

end Flows.Framework.TimeMeans
end
