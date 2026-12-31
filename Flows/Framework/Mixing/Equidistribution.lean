module

public import Flows.Framework.Mixing.LandingScale

/-! # Approximate landing implies exponential equidistribution

The only decay input is the estimate for regular profiles on
unstable plaques. The scale depends on time, never on the test.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}

/-- Exponential equidistribution. The signed
mass multiplies the invariant mean for every admissible test. -/
def Equidistributes (ψ : BorelFlow M) (μ : Measure M) (σ : SignedMeasure M) : Prop :=
  ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
    |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂μ)| ≤ P * L * Real.exp (-d*t)

/-- Initial times. Total variation controls the
error before the scale choice reaches the landing threshold. -/
theorem FlowTest.initial (hg : FlowTest ψ L g) (hm : μ univ = 1)
    (σ : SignedMeasure M) (ht : t ≤ 2*C) (hd : 0 < d) :
    |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂μ)| ≤
      (2 * σ.totalVariation.real univ * Real.exp (d*(2*C))) * L * Real.exp (-d*t) := by
  have hv : |σ univ| ≤ σ.totalVariation.real univ := by
    rw [← signedTest_one]
    exact signedTest_bound _ (FlowTest.one ψ).bound
  have h₁ : 1 ≤ Real.exp (d*(2*C)) * Real.exp (-d*t) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ σ.totalVariation.real univ + σ.totalVariation.real univ * 1 :=
      add_le_add (signedTest_bound σ (fun x => hg.bound _))
        (mul_le_mul hv (hg.mean hm) (abs_nonneg _) ((abs_nonneg _).trans hv))
    _ = 2 * σ.totalVariation.real univ * 1 * 1 := by ring
    _ ≤ 2 * σ.totalVariation.real univ * L *
        (Real.exp (d*(2*C)) * Real.exp (-d*t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg.constant (by positivity)) h₁
        zero_le_one (by have := hg.constant; positivity)
    _ = _ := by ring

namespace LandsWith
open LandingScale
variable (h : LandsWith.{v} T σ C A a c α R)
include h

/-- Late times. The scale choice absorbs both
powers of the approximation cost into the plaque decay. -/
theorem late (hp : PlaqueRate T μ α R P d) (hm : μ univ = 1)
    (hq : 0 < q) (hd : q ≤ d) (hc : q ≤ c) (hg : FlowTest ψ L g) (ht : 2*C ≤ t) :
    let s := min (slope C A q * a) (q/2)
    |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂μ)| ≤
      (2*C + max P (2*(1+2*R)) * C^2) * L * Real.exp (-s*t) := by
  let κ := slope C A q
  obtain ⟨hk,h₁,h₂⟩ := admissible h.upper h.growth hq
  have hC := h.upper
  have hR := h.radius
  have hl := hg.constant
  have ht' : 0 ≤ t := by linarith
  obtain ⟨hδ,htime⟩ := threshold hk ht' h₁ ht
  obtain ⟨D⟩ := h.approximations _ (Real.exp_pos _) hδ
  obtain ⟨he,hf⟩ := powers (a := a) ht' h₂ (min_le_left _ _) (min_le_right _ _)
  refine (D.scale_error hp hm hq hd hc hg htime).trans ?_
  convert add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*C*L by positivity))
    (mul_le_mul_of_nonneg_left hf (show 0 ≤ max P (2*(1+2*R))*C^2*L by positivity)) using 1 <;>
    ring

/-- Uniform constants. Only the prefactor for
initial times depends on the total variation of the signed
measure. The exponential rate is independent of this variation. -/
theorem uniform (hp : PlaqueRate T μ α R P d) (hm : μ univ = 1) (hd : 0 < d) :
    let q := min c d
    let s := min (slope C A q * a) (q/2)
    let B := max (2*C + max P (2*(1+2*R)) * C^2)
      (2 * σ.totalVariation.real univ * Real.exp (s*(2*C)))
    0 < B ∧ 0 < s ∧ ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
      |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂μ)| ≤ B * L * Real.exp (-s*t) := by
  intro q s B
  have hq : 0 < q := lt_min h.decay hd
  have hs : 0 < s := lt_min (mul_pos (admissible h.upper h.growth hq).1 h.accuracy)
    (half_pos hq)
  have hC := h.upper
  have hR := h.radius
  refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),hs,?_⟩
  intro L g hg t _
  have hl := hg.constant
  rcases le_total (2*C) t with ht | ht
  · exact (h.late hp hm hq (min_le_right _ _) (min_le_left _ _) hg ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) (Real.exp_pos _).le)
  · exact (hg.initial hm σ ht hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)

end LandsWith

/-- Forward implication given plaque decay.
For the measure of the tower, the estimate for regular profiles
implies exponential equidistribution of every landing measure. -/
theorem Lands.equidistributes (h : Lands.{v} T σ) (V : T.Realization)
    (hp : ∀ α R : ℝ, 0 < α → α ≤ 1 → 1 ≤ R →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ PlaqueRate T V.phaseMeasure α R P d) :
    Equidistributes ψ V.phaseMeasure σ := by
  obtain ⟨C,A,a,c,α,R,hl⟩ := h
  obtain ⟨P,d,_,hd,hp'⟩ := hp α R hl.exponent.1 hl.exponent.2 hl.radius
  exact ⟨_,_,hl.uniform hp' V.phase_invariant.1 hd⟩
end Flows.Framework
