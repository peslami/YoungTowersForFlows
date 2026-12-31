module

public import Flows.Anosov.Equilibrium.AppendixPlaqueIntegrals

/-! # Measurability of the box integral in strong coordinates -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P c α K : ℝ} {U : Passage.Box A}

/-- Continuity on the box.
Cancellation of the time translations reduces the density to two continuous factors. -/
theorem strong_continuous (hφ : HolderControl φ α K) (hα : 0 < α)
    {S : Set Coordinates} (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) :
    ContinuousOn (strongDensity U φ P c) S := by
  let H := outer_origin U
  let I := labels U ×ˢ labels U
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  have hi : IsCompact I := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hd : ContinuousOn (disk U.b) I :=
    U.b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) H.target
  have ho : ContinuousOn (uncurry H.oU) I :=
    A.joint.comp_continuousOn ((LeafDistance.height_continuous U).prodMk hd)
  let p := fun z : I => H.oU z.val.1 0
  let q := fun z : I => H.oU 0 z.val.2
  let u := fun z : I => H.oU z.val.1 z.val.2
  have hp : Continuous p := ho.comp_continuous
    (continuous_subtype_val.fst.prodMk continuous_const) (fun z => ⟨z.property.1,hz⟩)
  have hq : Continuous q := ho.comp_continuous
    (continuous_const.prodMk continuous_subtype_val.snd) (fun z => ⟨hz,z.property.2⟩)
  have hu : Continuous u := continuousOn_iff_continuous_domRestrict.mp ho
  have hs : Continuous (fun z : I => -H.D z.val.1 z.val.2) :=
    (continuousOn_iff_continuous_domRestrict.mp (Records.continuous_D H hi)).neg
  obtain ⟨a,R,ha,hR,h⟩ := outer_tracking U
  have hm := A.backward.omega_continuous hφ hα ha hR.le hq hu
    (continuous_const (y := -(0:ℝ))) (fun z => by
      rw [neg_zero]; exact (h _ z.property.1 _ z.property.2).2) P
  have hn := A.omega_continuous hφ hα ha hR.le hp hu hs
    (fun z => (h _ z.property.1 _ z.property.2).1) P
  have hc : ContinuousOn (transverseDensity A φ P c (fun z => H.oU z.1 0)
      (fun z => H.oU 0 z.2) (uncurry H.oU) (fun z => -H.D z.1 z.2)) I :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_const.mul (Real.continuous_exp.comp (hm.add hn)))
  apply (hc.comp continuous_fst.continuousOn hl).congr
  intro z hz'
  have he := product_cancellation (h _ (hl hz').1 _ (hl hz').2).2 hφ hα ha hR.le
    (H.oU z.1.1 0) P (-H.D z.1.1 z.1.2) z.2
  exact congrArg (fun t => c * exp t) he

end Flows.Anosov.Equilibrium
