module

public import Flows.Anosov.Geometry.ChartDerivative

/-! # Approximating a field on shrinking neighborhoods -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {ι E : Type} {U : ι → Set E} {C : ℝ}

/-- Removal of a uniform error.
Iterate the improvement and let the additive error tend to zero. -/
theorem halve {f g : ι → E → E → ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, f i x y ≤ g i x y + C)
    (hs : ∀ δ : ℝ, 0 ≤ δ → (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, f i x y ≤ g i x y + δ) →
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, f i x y ≤ g i x y + δ/2) :
    ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, f i x y ≤ g i x y := by
  have h (n : ℕ) : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i,
      f i x y ≤ g i x y + C * (1/2 : ℝ)^n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact hs _ (by positivity) ih
  intro i x hx y hy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hl := (tendsto_const_nhds (x := g i x y)).add (ht.const_mul C)
  simpa using ge_of_tendsto hl (.of_forall fun n => h n i x hx y hy)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f g : E → ℝ} {ε B : ℝ}

/-- First order approximation.
At a fixed point control both the derivative and the local error divided by distance. -/
def Approx (f g : E → ℝ) (x : E) (B ε : ℝ) : Prop :=
  DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ B ∧ g x = f x ∧
    ∀ᶠ y in 𝓝 x, ‖f y - g y‖ ≤ ε * ‖y-x‖

/-- Differentiability from local approximations.
Choose a convergent subsequence of derivatives. For a given accuracy
only one neighborhood is needed. -/
theorem approx_limit [FiniteDimensional ℝ E] (h : ∀ n : ℕ, ∃ g : E → ℝ,
    Approx f g x B (C * (1/2)^n)) :
    DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ B := by
  choose g hg using h
  let := FiniteDimensional.proper ℝ (E →L[ℝ] ℝ)
  let S := Metric.closedBall (0 : E →L[ℝ] ℝ) B
  have hS : IsCompact S := isCompact_closedBall _ _
  have hb (n : ℕ) : fderiv ℝ (g n) x ∈ S := by simpa [S] using (hg n).2.1
  obtain ⟨L,hL,φ,hφ,hl⟩ := hS.tendsto_subseq hb
  have hd : HasFDerivAt f L x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < c/3 := by positivity
    have ht : Tendsto (fun n => C * (1/2 : ℝ)^(φ n)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp hφ.tendsto_atTop).const_mul C
    obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds hc')).and
      (hl.eventually (Metric.ball_mem_nhds L hc'))).exists
    have hh : ‖fderiv ℝ (g (φ n)) x - L‖ ≤ c/3 := by
      simpa only [← dist_eq_norm,Function.comp_apply] using (Metric.mem_ball.mp hn').le
    obtain ⟨hd,_,hx,hy⟩ := hg (φ n)
    have he := (hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt).def hc'
    filter_upwards [hy,he] with y hy he
    let D := fderiv ℝ (g (φ n)) x
    have hr : ‖(D-L) (y-x)‖ ≤ c/3 * ‖y-x‖ :=
      ((D-L).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    calc
      _ = ‖(f y - g (φ n) y) + (g (φ n) y - g (φ n) x - D (y-x)) +
          (D-L) (y-x)‖ := by rw [hx,sub_apply]; congr 1; abel
      _ ≤ c/3 * ‖y-x‖ + c/3 * ‖y-x‖ + c/3 * ‖y-x‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (hy.trans (mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _))) he)) hr)
      _ = _ := by ring
  rw [hd.fderiv]
  exact ⟨hd.differentiableAt, by simpa [S] using hL⟩

end Flows.Anosov.Charts
