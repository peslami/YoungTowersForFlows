module

public import Flows.Anosov.Equilibrium.EquilibriumMeasuredProduct
public import Flows.Anosov.Passages.TransverseMarginalPowers
public import Flows.Anosov.Passages.TransverseFormula

/-! # Transverse densities and prescribed inner intervals -/

@[expose] public section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov
open Equilibrium Transverse Relative Visits

open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {U : Passage.Box A} {μ : Measure M} {I J : Set ℝ} {η : ℝ}

/-- Product on the larger disk.
The rectangle fixes the normalization only.
The two measures, their estimates and the density extend to the
outer disk. Each origin of strong heights can be chosen afterwards. -/
structure TransverseProduct (B : MeasuredBox μ U) (I J : Set ℝ) (η : ℝ) : Prop where
  positive : 0 < B.m.real (I ×ˢ J)
  first : B.ν = firstMarginal B.m I J (labels U)
  second : B.σ = secondMarginal B.m I J (labels U)
  horizontal : B.ν.real I = 1
  vertical : B.σ.real J = 1
  holder : Weight (labels U ×ˢ labels U) η B.H
  xPowers : MarginalPowers B.ν (labels U)
  yPowers : MarginalPowers B.σ (labels U)
  heights : ∀ x, ∀ hx : x ∈ labels U, ∀ y, ∀ hy : y ∈ labels U,
    let R := disk_origin U hx hy
    ∀ S : Set Coordinates, MeasurableSet S → MapsTo Prod.fst S (labels U ×ˢ labels U) →
      let m := ∫⁻ z in S, ENNReal.ofReal (B.H z.1) ∂(B.ν.prod B.σ).prod volume
      (S ⊆ U.b.target → μ (U.b.symm '' S) = m) ∧
      (MapsTo (shiftHeight (Function.uncurry R.u)) S U.b.target →
        μ ((fun z : Coordinates => A.act z.2 (R.oU z.1.1 z.1.2)) '' S) = m) ∧
      (MapsTo (shiftHeight (Function.uncurry R.s)) S U.b.target →
        μ ((fun z : Coordinates => A.act z.2 (R.oS z.1.1 z.1.2)) '' S) = m)

/-- Choosing the extended marginals.
The opposite coordinate is integrated over the
original interval in each marginal, even outside the original rectangle. -/
theorem transverse_product (B : MeasuredBox μ U)
    (hw : Weight (labels U ×ˢ labels U) η B.H) (he : 0 < η)
    (hi : I ⊆ labels U) (hj : J ⊆ labels U) (hI : OrdConnected I) (hJ : OrdConnected J)
    (hx : (interior I).Nonempty) (hy : (interior J).Nonempty) :
    ∃ T : MeasuredBox μ U, T.m = B.m ∧ TransverseProduct T I J η := by
  let := B.finite
  let := B.first
  let := B.second
  obtain ⟨T,ht,h₁,h₂,h₃,h₄,hh,_,_⟩ := measured_box B.inside B.density hw he
    B.horizontal B.vertical hi hj hI hJ hx hy
  let := T.finite
  let := T.first
  let := T.second
  have hk : IsCompact (labels U) := isCompact_closedBall _ _
  have ho : OrdConnected (labels U) := (outer_origin U).first
  have hn := hx.mono (interior_mono hi)
  refine ⟨T,ht,?_,by rw [ht]; exact h₁,by rw [ht]; exact h₂,h₃,h₄,hh,
    T.horizontal.all_intervals hk ho hn,T.vertical.all_intervals hk ho hn,?_⟩
  · have h := (T.density.rectangle hi hj hI.measurableSet hJ.measurableSet).1
    rw [h₃,h₄,mul_one,mul_one] at h
    exact T.density.lower.trans_le h
  intro x hx y hy R S hs hl m
  exact ⟨fun ht => (T.inside S ht hs).trans
    (T.density.time hk.measurableSet hk.measurableSet hs hl),
    T.inside.strong_density R T.density hs hl⟩

end Flows.Anosov
