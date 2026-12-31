module

public import Flows.Framework.Replacement.RealizedUnfolding

/-! # Phase projection at all integer origins -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension

/-- Change of stable origin. The stable return
identity holds at every height on one full measure set of base points. -/
theorem return_orbit : ∀ᵐ p ∂V.E.m, ∀ s,
    orbit ψ T.b V.π p (V.D.r p + s) = orbit ψ T.b V.π (V.D.R p) s := by
  have hm : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  filter_upwards [V.forward_eq,V.roof_eq,hm.quasiMeasurePreserving.ae V.E.strip,
    V.prepend_eq] with p h1 h2 h3 h4
  intro s
  rw [h1,h2]
  simp only [orbit,forward,h4,add_comm (T.B.timeS p.1) s,ψ.add,
    T.returnS (V.E.label p.1) p.1 h3]

/-- Projection along the full orbit.
Read the same phase point from any integer origin. -/
theorem origin_phase : ∀ᵐ z ∂V.towerMeasure, ∀ i : ℤ,
    uncurry (orbit ψ T.b V.π) (V.D.atOrigin i z) = uncurry (orbit ψ T.b V.π) z := by
  apply Measure.smul_absolutelyContinuous.ae_le
  apply ae_restrict_of_ae
  have hf := ae_all_iff.mpr (Suspension.project_forward V.preserves V.return_orbit)
  have hb := ae_all_iff.mpr (Suspension.project_backward V.preserves V.return_orbit)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf.and hb)] with z hz
  intro i
  cases i with
  | ofNat n =>
    simp only [Suspension.atOrigin,Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact hz.1 n z.2
  | negSucc n =>
    rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega]
    simp only [Suspension.atOrigin,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    exact hz.2 (n+1) z.2

/-- Preceding interval. Use unstable height
as the last coordinate and include the departure endpoint. -/
def previousRegion : Set Z := {z | z.2 ∈ Ico (-V.previousTime z.1.2) 0}

/-- Measurable preceding interval.
The length depends only on the past. -/
theorem measurable_previousRegion : MeasurableSet V.previousRegion :=
  (measurableSet_le (V.measurable_previousTime.comp (measurable_snd.comp measurable_fst)).neg
    measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)

end
end Realization
end YoungStructure
end Flows.Framework
