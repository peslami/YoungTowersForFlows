module

public import Flows.Anosov.Scales.ScalesSRBData
public import Flows.Anosov.Scales.VisitsMeasuredOneEnd
public import Flows.Anosov.Scales.VisitsProjectedLevel

/-! # Displacements with the ordinary visit -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Relative Passage Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {χ : M → ℝ} {η G a : ℝ}

/-- For Lemma 14.3. Fixed first label.
Use a constant cutoff in the one-sided displacement construction. -/
theorem fixed_ordinary_displacements (hχ : Visit χ) (hs : tsupport χ ⊆ U.core)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hh : Framework.HolderControl χ η G) (ha : 0 < a) (hm : a < (∫ p, χ p ∂μ)/3)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r)
    {c d θ : ℝ} (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hJ : Icc p q ⊆ Icc c d)
    (hZ : (fun w => (U.b w).1.1) '' tsupport χ ⊆ interior (Icc x z))
    (hθ : 0 < θ) (h₁ : θ ≤ 1)
    (ho : ∀ Z, OneEnd U (Icc x z) Z c d p q θ) :
    let X := fun w => (U.b w).1.1
    let Z := X '' tsupport χ
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
    let w := fun ε => realWeight A χ a ε γ
    IsCompact Z ∧ X '' {p | 0 < χ p} ⊆ Z ∧
      Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ w := by
  intro X Z γ ν σ w
  obtain ⟨hc,_,hz⟩ := projected_support hs
  refine ⟨hc,hz,?_⟩
  let F : M → ℝ := fun _ => -1
  have hF : Framework.HolderControl F η 1 :=
    ⟨zero_le_one,by simp [F],by intro x y; simp only [F,sub_self,norm_zero,one_mul]; positivity⟩
  have hn : (∫ p, F p ∂μ) < 0 := by simp [F,integral_const,Measure.real,hμ]
  obtain ⟨h₀,heq⟩ := constant_cutoff A F χ
  have ho' := h₀.fixed_one_end hχ B hp he hμ hη hF hh hn ha (by rwa [heq])
    (.inr rfl) hU hy t hx hpq hi hj hJ hc hZ hθ h₁ (ho Z)
  rw [heq] at ho'
  exact ho'

/-- Ordinary visit.
Retain the dyadic family and its common image bounds. -/
theorem ordinary_displacements (hχ : Visit χ) (hs : tsupport χ ⊆ U.core)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hh : Framework.HolderControl χ η G) (ha : 0 < a) (hm : a < (∫ p, χ p ∂μ)/3)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r)
    {c d θ : ℝ} (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hJ : Icc p q ⊆ Icc c d)
    (hZ : (fun w => (U.b w).1.1) '' tsupport χ ⊆ interior (Icc x z))
    (hθ : 0 < θ) (h₁ : θ ≤ 1)
    (ho : ∀ Z, OneEnd U (Icc x z) Z c d p q θ) :
    let X := fun w => (U.b w).1.1
    let Z := X '' tsupport χ
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
    let w := fun ε => realWeight A χ a ε γ
    IsCompact Z ∧ X '' {p | 0 < χ p} ⊆ Z ∧
      Displacements (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ w := by
  obtain ⟨hc,hz,hf⟩ := fixed_ordinary_displacements hχ hs B hp he hμ hη hh ha hm hU
    hy t hx hpq hi hj hJ hZ hθ h₁ ho
  exact ⟨hc,hz,hf.displacements⟩

end Flows.Anosov.Scales
