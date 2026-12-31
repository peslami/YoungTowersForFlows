module

public import Flows.Anosov.Equilibrium.AppendixWeakAmbient

/-! # Density of the weak stable measure -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Weak stable density in stable label and time.
The density vanishes outside the prescribed label interval. -/
def weakDensity (U : Passage.Box A) (φ : M → ℝ) (P j : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  ((labels U) ×ˢ univ).indicator (fun z =>
    ENNReal.ofReal (exp (A.omegaMinus φ P ((outer_origin U).oU 0 z.1)
      (A.act z.2 ((outer_origin U).oS j z.1)) (plaqueTime U j z.2 z.1))))

/-- The time-dependent factor.
First move to the point of the original unstable arc, then translate it in time. -/
theorem weak_density_eq (hj : j ∈ labels U) (hy : y ∈ labels U)
    (hφ : HolderControl φ α K) (hα : 0 < α) (P t : ℝ) :
    let R := outer_origin U
    weakDensity U φ P j (y,t) = ENNReal.ofReal (exp
      (A.omegaMinus φ P (R.oU 0 y) (R.oU j y) 0 +
        A.logCost φ P (plaqueTime U j t y) (R.oU j y))) := by
  intro R
  obtain ⟨a,r,ha,hr,h⟩ := outer_tracking U
  let b := plaqueTime U j t y
  have ht : A.backward.Tracks (R.oU j y) (A.act b (R.oU j y)) (-b) a 0 := by
    simpa only [backward_act,neg_neg] using A.backward.tracks_act (R.oU j y) (-b) a
  have he := Tracks.minus_cocycle (σ := 0) (τ := b)
    (by rw [neg_zero]; exact (h _ hj _ hy).2 :
      A.backward.Tracks (R.oU 0 y) (R.oU j y) (-0) a r)
    ht hφ hα ha hr.le le_rfl P
  rw [zero_add,(A.omega_flow φ P (R.oU j y) b).2,neg_sub] at he
  rw [weakDensity,indicator_of_mem (show (y,t) ∈ labels U ×ˢ (univ : Set ℝ) from
    ⟨hy,mem_univ _⟩),stable_point,he]
  rfl

include H in
/-- Measurability of the weak stable density.
The two factors are continuous on the whole strip, even for unbounded time. -/
theorem weak_density_meas (hj : j ∈ labels U) : Measurable (weakDensity U φ P j) := by
  classical
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  let R := outer_origin U
  let S := labels U ×ˢ (univ : Set ℝ)
  have hi : MeasurableSet S := measurableSet_closedBall.prod MeasurableSet.univ
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      A.omegaMinus φ P (R.oU 0 z.1) (R.oU j z.1) 0 +
        A.logCost φ P (plaqueTime U j z.2 z.1) (R.oU j z.1)) S := by
    have hd : ContinuousOn (disk U.b) (labels U ×ˢ labels U) :=
      U.b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) R.target
    have ho : ContinuousOn (uncurry R.oU) (labels U ×ˢ labels U) :=
      A.joint.comp_continuousOn ((height_continuous U).prodMk hd)
    have hp : Continuous (fun z : S => R.oU 0 z.val.1) :=
      (H.axes U).E.continuous.comp_continuous continuous_subtype_val.fst (fun z => z.property.1)
    have hq : Continuous (fun z : S => R.oU j z.val.1) := ho.comp_continuous
      (continuous_const.prodMk continuous_subtype_val.fst) (fun z => ⟨hj,z.property.1⟩)
    have ht : Continuous (fun z : S => plaqueTime U j z.val.2 z.val.1) := by
      have he := (plaqueTime_continuous hj 0).comp_continuous
        (f := fun z : S => z.val.1) continuous_subtype_val.fst (fun z => z.property.1)
      simp only [comp_def,plaqueTime,zero_add] at he
      exact continuous_subtype_val.snd.add he
    obtain ⟨a,r,ha,hr,h⟩ := outer_tracking U
    have hm := A.backward.omega_continuous hφ hα ha hr.le hp hq
      (continuous_const (y := -(0:ℝ))) (fun z => by
        rw [neg_zero]; exact (h _ hj _ z.property.1).2) P
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hm.add (A.logCost_continuous (hφ.continuous hα) hq ht P))
  convert (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn hc)).measurable_piecewise
      (continuousOn_const (c := 0)) hi using 1
  funext z
  by_cases hz : z ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hz]
    exact weak_density_eq hj hz.1 hφ hα P z.2
  rw [piecewise_eq_of_notMem _ _ _ hz,weakDensity,indicator_of_notMem hz]

end ProductFamilies
end Flows.Anosov.Equilibrium
