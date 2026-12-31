module

public import Flows.Anosov.Sections.SectionMixing
public import Flows.Anosov.Sections.SectionIntervalBox

/-! # Application to a corrected visit -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open scoped NNReal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}


variable {Q} {P : Parameters A} {I : ArcCell} {J Z : Set ℝ}
    {χ F : M → ℝ} {K' : ℝ≥0} {φ : ℝ → ℝ} {D E u v : ℝ}

/-- Mixing with the same cutoff in both estimates. -/
theorem measured_star (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (H : Q.UniformReturns (B U hU).m c ρ ζ K C)
    {β : ℝ} (hw₀ : Weight (labels U ×ˢ labels U) β (B U hU).H)
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hβ : 0 < β)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    (hI : I.closed = Q.origins.I) (hJ : Icc u v = Q.origins.J) (hj : Q.origins.J ⊆ J)
    (huv : u < v) (hi : I.closed ⊆ ball (0:ℝ) U.r) (hj' : Icc u v ⊆ ball (0:ℝ) U.r)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    {η : ℝ} (hη : 0 < η) (hF : HolderControl F η E) (hf : (∫ p, F p ∂μ) < 0)
    (hχ : Visit χ) (hh : HolderControl χ η D)
    (h : Cutoff K' φ) (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (ha : 0 < a) (hm : a < (∫ x, visits A F χ φ x ∂μ)/3)
    (hk : IsCompact Z) (hz : Z ⊆ interior I.closed)
    (hX : (fun z => (U.b z).1.1) '' {z | 0 < visits A F χ φ z} ⊆ Z)
    (hu : Q.InTube c (visits A F χ φ) Z)
    (hd : Displacements (A.coefficients U.b).time I.closed J Z
      (firstMarginal (B U hU).m I.closed (Icc u v) I.closed)
      (secondMarginal (B U hU).m I.closed (Icc u v) (Icc u v))
      (fun e => realWeight A (visits A F χ φ) a e
        (fun r => strong (outer_origin U) ((r,0),0)))) : Q.FirstReturnStar μ c := by
  have hzero := mem_ball_self (x := (0:ℝ)) U.pos
  have hw := measured_box_visit B hv he hμ hU hzero 0 huv hi hj' hη hF hf hχ hh h h₀
    ha hm hk hz hX hd
  have hd' := h.bounds hχ B hv he hμ hη hF hh hf ha hm h₀ hU hzero 0 0 le_rfl I.lt huv hi hj'
  dsimp only at hw hd'
  change DeficitBounds _ _ (firstMarginal _ I.closed _ I.closed) I.closed _ _ _ _ at hd'
  rw [hI,hJ] at hw hd'
  let _ := (B U hU).finite
  have hn : (interior Q.origins.I).Nonempty := by
    rw [← hI,ArcCell.closed,interior_Icc]
    exact nonempty_Ioo.mpr I.lt
  have hn' : (interior Q.origins.J).Nonempty := by
    rw [← hJ,interior_Icc]
    exact nonempty_Ioo.mpr huv
  have h₄ : Q.origins.I ⊆ labels U := by rw [← hI]; exact hi.trans (inner_labels U)
  have h₅ : Q.origins.J ⊆ labels U := by rw [← hJ]; exact hj'.trans (inner_labels U)
  obtain ⟨R⟩ := interval_of_box (B U hU) hw₀ hβ h₄ h₅
    (by rw [← hI]; exact ordConnected_Icc) (by rw [← hJ]; exact ordConnected_Icc) hn hn'
  exact H.first_return_star R hs ht (B U hU).inside hv he hμ hβ hn hx hy hI hj hw hu h₁ h₂ h₃ ha hd'

/-- Rates for the corrected visit. -/
theorem measured_mixing (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (H : Q.UniformReturns (B U hU).m c ρ ζ K C)
    {β : ℝ} (hw₀ : Weight (labels U ×ˢ labels U) β (B U hU).H)
    (hs : Q.Separated c) (ht : A.TwoSided U.b Q.origins.I Q.origins.J ε)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hβ : 0 < β)
    (hx : ∀ x z : Q.origins.I, dist x z ≤ 1)
    (hy : ∀ y v : Q.origins.J, dist y v ≤ 1)
    (hI : I.closed = Q.origins.I) (hJ : Icc u v = Q.origins.J) (hj : Q.origins.J ⊆ J)
    (huv : u < v) (hi : I.closed ⊆ ball (0:ℝ) U.r) (hj' : Icc u v ⊆ ball (0:ℝ) U.r)
    (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0) (h₃ : Q.origins.h = 0)
    {η : ℝ} (hη : 0 < η) (hF : HolderControl F η E) (hf : (∫ p, F p ∂μ) < 0)
    (hχ : Visit χ) (hh : HolderControl χ η D)
    (h : Cutoff K' φ) (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (ha : 0 < a) (hm : a < (∫ x, visits A F χ φ x ∂μ)/3)
    (hk : IsCompact Z) (hz : Z ⊆ interior I.closed)
    (hX : (fun z => (U.b z).1.1) '' {z | 0 < visits A F χ φ z} ⊆ Z)
    (hu : Q.InTube c (visits A F χ φ) Z)
    (hd : Displacements (A.coefficients U.b).time I.closed J Z
      (firstMarginal (B U hU).m I.closed (Icc u v) I.closed)
      (secondMarginal (B U hU).m I.closed (Icc u v) (Icc u v))
      (fun e => realWeight A (visits A F χ φ) a e
        (fun r => strong (outer_origin U) ((r,0),0))))
    (p q : ℝ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate A.borelFlow μ ℝ p q P d ∧
      CorrelationRate A.borelFlow μ ℂ p q (4*P) d := by
  exact (measured_star B hU H hw₀ hs ht hv he hμ hβ hx hy hI hJ hj huv hi hj' h₁ h₂ h₃
    hη hF hf hχ hh h h₀ ha hm hk hz hX hu hd).rates p q hp₀ hp₁ hq₀ hq₁
