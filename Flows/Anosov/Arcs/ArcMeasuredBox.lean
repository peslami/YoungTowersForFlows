module

public import Flows.Anosov.Arcs.ArcSlab
public import Flows.Anosov.Arcs.ArcApplication
public import Flows.Anosov.Arcs.ArcProduct
public import Flows.Anosov.Arcs.ArcProductDisk

/-! # The prescribed transverse rectangle -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow Visits Transverse Records Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A}
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {α h : ℝ} {I' : Set ℝ}

/-- The arc box on a prescribed disk.
The strong heights range in a closed slab in the chart. The two
marginals are exactly those on the prescribed transverse rectangle. -/
theorem measured_box (B : MeasuredBox μ U)
    (hw : Weight (labels U ×ˢ labels U) α B.H) (ha : 0 < α) (Q : PlaqueDomain U)
    (hi : (interior Q.origins.I).Nonempty) (hj : (interior Q.origins.J).Nonempty)
    (hk : IsCompact I') (hs : I' ⊆ interior Q.origins.I)
    (hh : 0 < h) (ht : MapsTo (shiftHeight (Function.uncurry Q.origins.u))
      (slab Q.origins h) U.b.target) :
    let R := Q.origins
    ∃ b : Box A.borelFlow, b.I = R.I ∧ b.J = R.J ∧ b.inner = I' ∧ b.h = h ∧ b.arc = R.oU ∧
      b.ν = firstMarginal B.m R.I R.J R.I ∧ b.σ = secondMarginal B.m R.I R.J R.J ∧
      EqOn b.D (Function.uncurry R.D) (R.I ×ˢ R.J) ∧ ArcProduct B.m R.I R.J b.H ∧ InChart A μ b := by
  intro R
  let := B.finite
  obtain ⟨H,hH⟩ := product B hw ha Q.first Q.second R.first R.second hi hj
    (Q.horizontal_inside.trans (inner_labels U)) (Q.vertical_inside.trans (inner_labels U))
  obtain ⟨_,D,he,hd⟩ := motion_estimates Q
  obtain ⟨hc,_⟩ := slab_data R Q.first Q.second ht
  obtain ⟨K,η,hK,hη,hv⟩ := strong_inverse R Q.first Q.second ht
  have sub : (R.I ×ˢ R.J) ×ˢ Ioo (-h) h ⊆ slab R h :=
    prod_mono Subset.rfl Ioo_subset_Icc_self
  have hm : ContinuousOn (Function.uncurry R.oU) (R.I ×ˢ R.J) := by
    have hn := hc.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousOn
      (show MapsTo (fun z : ℝ × ℝ => (z,(0:ℝ))) (R.I ×ˢ R.J) (slab R h)
        from fun _ hz => ⟨hz,neg_nonpos.mpr hh.le,hh.le⟩)
    simpa [Function.comp_def,Function.uncurry,strong,A.zero] using! hn
  have hinj : InjOn (strong R) (slab R h) := by
    intro z hz w hzw heq
    have h' := hv _ hz _ hzw
    rw [heq,dist_self,Real.zero_rpow hη.1.ne',mul_zero] at h'
    exact dist_le_zero.mp h'
  let b : Box A.borelFlow := {
    I := R.I
    J := R.J
    inner := I'
    compact := Q.first
    connected := R.first
    stableCompact := Q.second
    stableConnected := R.second
    innerCompact := hk
    inside := hs
    stableWidth := hj
    h := h
    height := hh
    arc := R.oU
    joint := hm
    inj := hinj.mono sub
    ν := firstMarginal B.m R.I R.J R.I
    σ := secondMarginal B.m R.I R.J R.J
    mass := hH.masses.1
    full := hH.masses.2.1
    stableMass := hH.masses.2.2.1
    stableFull := hH.masses.2.2.2
    H := H
    regular := hH.regular
    bounds := hH.bounds.1
    stableBounds := hH.bounds.2
    inverse := by
      refine ⟨K,η,hK,hη,?_⟩
      intro x hx z hz y hy v hV s hS t hT
      exact hv ((x,y),s) (sub ⟨⟨hx,hy⟩,hS⟩) ((z,v),t) (sub ⟨⟨hz,hV⟩,hT⟩)
    D := D
    shifts := hd }
  refine ⟨b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,he,hH,?_,U.b,R,rfl,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨a,c,hdens⟩ := hH.density
  exact product_formula b rfl R Subset.rfl Subset.rfl (fun _ _ _ _ => rfl)
    B.inside hdens (ht.mono_left sub)

end Flows.Anosov.Arcs
