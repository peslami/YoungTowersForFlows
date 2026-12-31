module

public import Flows.Anosov.Visits.VisitsForward

/-! # Uniform bounds for forward visits -/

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
    {x y : M} {C H ν T η : ℝ}

/-- Integrated comparison.
Integrate the pointwise decay bound over an arbitrary duration. -/
theorem Cutoff.integrated (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ t, 0 ≤ t → dist (A.act t x) (A.act t y) ≤ C * exp (-ν*t))
    (ht : 0 ≤ T) :
    total A (visits A F χ φ) T x - total A (visits A F χ φ) T y ≤
      (H*C^η + K*exp B*(B*C^η*(ν*η)⁻¹)) * (ν*η)⁻¹ := by
  let D := H*C^η + K*exp B*(B*C^η*(ν*η)⁻¹)
  have hH := hh.nonneg
  have hB := hF.nonneg
  have hp : 0 ≤ D := by unfold D; positivity
  have hv := (h.visit hχ A (hF.continuous he)).integrable A
  have hc : Continuous (fun s : ℝ => D * exp (-(ν*η)*s)) := by fun_prop
  rw [total,total,← intervalIntegral.integral_sub (hv x _ _) (hv y _ _)]
  refine (intervalIntegral.integral_mono_on ht ((hv x _ _).sub (hv y _ _))
    (hc.intervalIntegrable _ _) (fun s hs => h.forward hχ hh hF he hC hν hd hs.1)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Passage.one_tail (mul_pos hν he) T) hp

/-- Stable plaque comparison.
Use the two estimates with the points interchanged. -/
theorem Cutoff.stable (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Chart M) (u v : ℝ × ℝ) (a : ℝ),
      A.Adapted b → Plante.ShortLift A b u v a → v.1 = u.1 →
      ∀ t : ℝ, 0 ≤ t →
        |total A (visits A F χ φ) t (b.symm (u,a)) -
          total A (visits A F χ φ) t (b.symm (v,A.advance b u v a))| ≤ D := by
  obtain ⟨C,ν,hC,hν,hc⟩ := Plante.rates A
  have hH := hh.nonneg
  have hB := hF.nonneg
  refine ⟨(H*C^η + K*exp B*(B*C^η*(ν*η)⁻¹)) * (ν*η)⁻¹,by positivity,?_⟩
  intro b u v a hb hl hv t ht
  have hd (s : ℝ) (hs : 0 ≤ s) := hl.stable hb (hc s hs).1 hv
  rw [abs_sub_le_iff]
  exact ⟨h.integrated hχ hh hF he hC.le hν hd ht,
    h.integrated hχ hh hF he hC.le hν (fun s hs => (dist_comm _ _).trans_le (hd s hs)) ht⟩

/-- Translation of the initial time.
Bound the two extra intervals by the size of the shift. -/
theorem Visit.translate (h : Visit χ) (A : Flow M) (t s : ℝ) (x : M) :
    |total A χ t (A.act s x) - total A χ t x| ≤ 2 * |s| := by
  have he := h.add A s t x
  rw [add_comm s t,h.add A t s] at he
  have hb (p : M) : |χ p| ≤ 1 := by
    rw [abs_of_nonneg (h.bounds p).1]
    exact (h.bounds p).2
  rw [show total A χ t (A.act s x) - total A χ t x =
    total A χ s (A.act t x) - total A χ s x by linarith only [he]]
  refine (abs_sub _ _).trans ?_
  linarith only [total_bound A hb s (A.act t x),total_bound A hb s x]


end Flows.Anosov.Visits
