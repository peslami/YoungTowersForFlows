module

public import Flows.Framework.Eigenfunctions.TowerEigen
public import ErgodicTheory.Spectral.EigenErgodic

/-! # Constant modulus on the section and the tower -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
variable {b : ℝ} {W : X → ℂ} {U : (ℕ → ι) → ℂ}

/-- Common value. Fix a past for which the
coordinate identity holds at almost every future. -/
theorem common_value {A : Type*} {u : X → A} {v : (ℕ → ι) → A}
    (he : ∀ᵐ p ∂T.ν.prod V.E.m.snd, u p.1 = v p.2) :
    ∃ a : A, ∀ᵐ x ∂T.ν, u x = a := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : NeZero V.E.m.snd := ⟨fun h => by simpa [h] using V.E.mass⟩
  have hs := Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod hs).exists
  exact ⟨v y,hy⟩

/-- Constant modulus. Taking norms removes the
shift phase for every frequency. -/
theorem eigen_modulus
    (he : ∀ᵐ p ∂T.ν.prod V.E.m.snd, V.correctedEigen b W p = U p.2) :
    ∃ a : ℝ, ∀ᵐ x ∂T.ν, ‖W x‖ = a := by
  apply V.common_value (u := fun x => ‖W x‖) (v := fun y => ‖U y‖)
  filter_upwards [he] with p hp
  rw [← hp,V.norm_correctedEigen]

/-- Constant on the tower.
A full set of futures lifts to a full set of tower points
after restriction to the roof and normalization. -/
theorem constant_tower {f : Lp ℂ 2 V.towerMeasure} {a : ℂ}
    (hv : ∀ᵐ z ∂V.towerMeasure, f z = Complex.exp (↑(b*z.2)*Complex.I) * W z.1.1)
    (ha : ∀ᵐ x ∂T.ν, ∀ s : ℝ, Complex.exp (↑(b*s)*Complex.I) * W x = a) :
    ∀ᵐ z ∂V.towerMeasure, f z = a := by
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have h : ∀ᵐ z ∂V.towerMeasure, ∀ s : ℝ,
      Complex.exp (↑(b*s)*Complex.I) * W z.1.1 = a :=
    Measure.ae_smul_measure (ae_restrict_of_ae
      (Measure.quasiMeasurePreserving_fst.ae (hf.quasiMeasurePreserving.ae ha))) _
  filter_upwards [hv,h] with z hz hs
  exact hz.trans (hs _)

/-- Zero frequency. The two coefficients agree
on the product measure, so each is essentially constant. -/
theorem invariant_tower {f : Lp ℂ 2 V.towerMeasure}
    (hv : ∀ᵐ z ∂V.towerMeasure, f z = W z.1.1)
    (he : ∀ᵐ p ∂T.ν.prod V.E.m.snd, W p.1 = U p.2) :
    ∃ a : ℂ, ∀ᵐ z ∂V.towerMeasure, f z = a := by
  obtain ⟨a,ha⟩ := V.common_value he
  refine ⟨a,V.constant_tower (b := 0) (W := W) ?_ ?_⟩
  · simpa using hv
  simpa using ha

/-- Reduction to a nonvanishing coefficient.
At nonzero frequency a nonzero constant modulus would give
a nonvanishing future coefficient on a full set. -/
theorem tower_constants_of_exclusion
    (hex : ∀ {b : ℝ} {W : X → ℂ} {U : (ℕ → ι) → ℂ}, b ≠ 0 →
      (∀ᵐ x ∂T.ν, W x ≠ 0) →
      (∀ᵐ p ∂T.ν.prod V.E.m.snd, V.correctedEigen b W p = U p.2) → False) :
    V.D.flow.EigenConstants V.towerMeasure V.tower_preserves := by
  intro b f he
  obtain ⟨W,U,_,_,_,hv,_,_,hp⟩ := V.tower_eigen f he
  by_cases hb : b = 0
  · subst b
    apply V.invariant_tower (W := W) (U := U)
    · simpa using hv
    simpa using hp
  obtain ⟨a,ha⟩ := V.eigen_modulus (b := b) (W := W) (U := U) hp
  have h0 : a = 0 := by
    by_contra hn
    refine hex (W := W) (U := U) hb ?_ hp
    filter_upwards [ha] with x hx
    exact norm_ne_zero_iff.mp (hx.trans_ne hn)
  refine ⟨0,V.constant_tower hv ?_⟩
  filter_upwards [ha] with x hx
  intro s
  rw [norm_eq_zero.mp (hx.trans h0),mul_zero]

/-- Projection from the suspension.
The stable origin and the height give a measure preserving
factor even when the projection has multiple preimages. -/
theorem phase_constants
    (hc : V.D.flow.EigenConstants V.towerMeasure V.tower_preserves) :
    ψ.EigenConstants V.phaseMeasure V.phase_invariant.2 := by
  have hp : MeasurePreserving (uncurry (NaturalExtension.orbit ψ T.b V.π))
      V.towerMeasure V.phaseMeasure :=
    ⟨NaturalExtension.measurable_orbit ψ T.stable_origin V.measurable,rfl⟩
  exact hc.factor _ hp (fun t => V.intertwines.mono fun _ hx => hx t)

end
end Flows.Framework.YoungStructure.Realization
