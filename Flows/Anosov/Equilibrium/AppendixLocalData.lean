module

public import Flows.Anosov.Equilibrium.AppendixProductWeight
public import Flows.Anosov.Records.ScalesLocalDirection

/-! # From transverse plaque formulas to a measured atlas -/

@[expose] public section
open Set Metric MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Equilibrium
open Transverse Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ ν σ : Measure M} {U : Passage.Box A}

/-- Transverse formula before normalization.
Retain the original transverse mass and both coordinate measures.
The interval estimates concern these unnormalized coordinate measures. -/
structure PlaqueProduct (μ : Measure M) (U : Passage.Box A) where
  m : Measure (ℝ × ℝ)
  first : Measure ℝ
  second : Measure ℝ
  finite : IsFiniteMeasure m
  horizontal : IsFiniteMeasure first
  vertical : IsFiniteMeasure second
  box : InBox μ U.b m
  left : IntervalBounds first (labels U)
  right : IntervalBounds second (labels U)
  formula : ∃ (φ : M → ℝ) (α K P c β a C T R : ℝ)
    (p q z : ℝ × ℝ → M) (s : ℝ × ℝ → ℝ),
    HolderControl φ α K ∧ (0 < α ∧ α ≤ 1) ∧ 0 < c ∧
    PlaqueCoordinates A (labels U ×ˢ labels U) p q z s β a C T R ∧
    m.restrict (labels U ×ˢ labels U) =
      ((first.prod second).restrict (labels U ×ˢ labels U)).withDensity
        (fun x => ENNReal.ofReal (transverseDensity A φ P c p q z s x))

/-- Normalized transverse product.
The normalized marginals inherit the available length estimates. -/
theorem PlaqueProduct.normalize (D : PlaqueProduct μ U) :
    ∃ (B : MeasuredBox μ U) (η : ℝ), (0 < η ∧ η ≤ 1) ∧ B.m = D.m ∧
      B.ν = firstMarginal D.m (labels U) (labels U) (labels U) ∧
      B.σ = secondMarginal D.m (labels U) (labels U) (labels U) ∧
      B.ν.real (labels U) = 1 ∧ B.σ.real (labels U) = 1 ∧
      Weight (labels U ×ˢ labels U) η B.H ∧
      (LengthBounds D.first (labels U) → LengthBounds B.ν (labels U)) ∧
      (LengthBounds D.second (labels U) → LengthBounds B.σ (labels U)) := by
  let _ := D.finite
  let _ := D.horizontal
  let _ := D.vertical
  obtain ⟨φ,α,K,P,c,β,a,C,T,R,p,q,z,s,hφ,hα,hc,H,he⟩ := D.formula
  obtain ⟨η,hη,h⟩ := transverse_weight (U := labels U ×ˢ labels U) A hφ hα H.exponent H.rate
  have hw := h P c hc p q z s C T R H
  have ho : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  have hn : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨u,v,hd⟩ := hw.density hη.1 ho.measurableSet ho.measurableSet he
  obtain ⟨B,hB⟩ := measured_box D.box hd hw hη.1 D.left D.right Subset.rfl Subset.rfl ho ho hn hn
  exact ⟨B,η,hη,hB⟩

/-- A common radius for three products.
Choose only the radius locally. The comparison measures remain fixed over all charts. -/
theorem local_data
    (hm : ∀ b, A.Adapted b → (0 : Flow.Coordinates) ∈ b.target →
      ∃ d > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < d → Nonempty (PlaqueProduct μ U))
    (hn : ∀ b, A.Adapted b → (0 : Flow.Coordinates) ∈ b.target →
      ∃ d > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < d →
        ∃ D : PlaqueProduct ν U, LengthBounds D.first (labels U))
    (hs : ∀ b, A.Adapted b → (0 : Flow.Coordinates) ∈ b.target →
      ∃ d > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < d →
        ∃ D : PlaqueProduct σ U, LengthBounds D.second (labels U)) :
    Scales.LocalData A μ ν σ := by
  intro b hb h₀
  obtain ⟨e,he,g⟩ := hm b hb h₀
  obtain ⟨r,hr,f⟩ := hn b hb h₀
  obtain ⟨t,ht,k⟩ := hs b hb h₀
  refine ⟨min e (min r t),lt_min he (lt_min hr ht),?_⟩
  intro U hu hd
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨D⟩ := g U hu h₁
  obtain ⟨E,hE⟩ := f U hu h₃
  obtain ⟨F,hF⟩ := k U hu h₄
  obtain ⟨B,_⟩ := D.normalize
  obtain ⟨N,_,_,_,_,_,_,_,_,hN,_⟩ := E.normalize
  obtain ⟨S,_,_,_,_,_,_,_,_,_,hS⟩ := F.normalize
  exact ⟨⟨B⟩,⟨N,hN hE⟩,⟨S,hS hF⟩⟩

end Flows.Anosov.Equilibrium
