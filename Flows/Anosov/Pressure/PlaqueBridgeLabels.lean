module

public import Flows.Anosov.Equilibrium.AppendixLabelDerivative

/-! # Uniform horizontal range of a short unstable segment -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}

/-- Reading a symmetric interval.
A lower bound on horizontal expansion gives both signs of the label increment
regardless of the direction of the arclength coordinate. -/
theorem symmetric_labels {f : ℝ → ℝ} {p d C : ℝ} (hd : 0 < d) (hc : 0 < C)
    (hf : ContinuousOn f (Icc (p-d) (p+d)))
    (h : ∀ x ∈ Icc (p-d) (p+d), ∀ y ∈ Icc (p-d) (p+d), x < y →
      y-x ≤ C * |f y - f x|) :
    ball (f p) (d/C) ⊆ f '' Icc (p-d) (p+d) := by
  have h₀ : p-d < p := by linarith
  have h₁ : p < p+d := by linarith
  have h₂ := (h₀.trans h₁).le
  have hl := left_mem_Icc.mpr h₂
  have hr := right_mem_Icc.mpr h₂
  have hp : p ∈ Icc (p-d) (p+d) := ⟨h₀.le,h₁.le⟩
  have hi : InjOn f (Icc (p-d) (p+d)) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with he'|he'|he'
    · have hh := h x hx y hy he'
      rw [he,sub_self,abs_zero,mul_zero] at hh
      linarith
    · exact he'
    have hh := h y hy x hx he'
    rw [he,sub_self,abs_zero,mul_zero] at hh
    linarith
  have h₃ : d/C ≤ |f p - f (p-d)| :=
    (div_le_iff₀' hc).mpr (by linarith only [h _ hl _ hp h₀])
  have h₄ : d/C ≤ |f (p+d) - f p| :=
    (div_le_iff₀' hc).mpr (by linarith only [h _ hp _ hr h₁])
  intro x hx
  rw [mem_ball,Real.dist_eq,abs_lt] at hx
  rw [← uIcc_of_le h₂]
  apply intermediate_value_uIcc (f := f) (a := p-d) (b := p+d)
  · rwa [uIcc_of_le h₂]
  rw [mem_uIcc]
  rcases hf.strictMonoOn_of_injOn_Icc' h₂ hi with hm|hm
  · rw [abs_of_pos (sub_pos.mpr (hm hl hp h₀))] at h₃
    rw [abs_of_pos (sub_pos.mpr (hm hp hr h₁))] at h₄
    exact .inl ⟨by linarith,by linarith⟩
  rw [abs_of_neg (sub_neg.mpr (hm hl hp h₀))] at h₃
  rw [abs_of_neg (sub_neg.mpr (hm hp hr h₁))] at h₄
  exact .inr ⟨by linarith,by linarith⟩

/-- Uniform label coverage.
Fix a box and an interval radius. The same label radius works on
every unit line whose specified segment lies in the outer box. -/
theorem unstable_range (U : Passage.Box A) (hd : 0 < δ) :
    ∃ r > 0, ∀ {a : ℝ} (D : LeafDistance A ℝ a), D.UnitLine → ∀ p,
      MapsTo D.point (Icc (p-δ) (p+δ)) U.outerBox →
      ball (U.b (D.point p)).1.1 r ⊆
        (fun x => (U.b (D.point x)).1.1) '' Icc (p-δ) (p+δ) := by
  obtain ⟨C,hC,g⟩ := compact_scale U.adapted U.compact_outer (fun _ hp => hp.1)
  have hc := zero_lt_one.trans_le hC
  refine ⟨δ/C,div_pos hd hc,?_⟩
  intro a D hD p hs
  have hh := hD.regular (p-δ) (p+δ) (by linarith)
  apply symmetric_labels (p := p) (f := fun x => (U.b (D.point x)).1.1) hd hc
  · exact (U.b.continuousOn.comp D.continuous.continuousOn (fun _ hx => (hs hx).1)).fst.fst
  intro x hx y hy hxy
  have hw := hh.horizontal_bound U.adapted (fun _ hz => (hs hz).1)
    (fun _ hz => g _ (hs hz)) hx hy hxy
  simp only [arcCoord,hD.speed,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hw
  linarith only [hw]

end Flows.Anosov.Flow.LeafDistance
