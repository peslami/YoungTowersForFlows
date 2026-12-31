module

public import Flows.Framework.Replacement.TowerUnfolding
public import Flows.Framework.Profiles.PastSums

/-! # Coordinates relative to the unstable origins -/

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

/-- Unfolding in the realized tower.
The original stable roof supplies the normalization. -/
theorem unfolding {k : Z → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z, ∑' i : ℤ, k (V.D.atOrigin i z) ∂V.towerMeasure) =
      (ENNReal.ofReal (∫ x, T.B.timeS x ∂T.ν))⁻¹ * ∫⁻ z, k z ∂V.E.m.prod volume := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have he := V.D.unfolding V.preserves hk
  have hm := (V.E.mean T.timeS T.integrable T.positive T.lower_ae).2.2
  rw [lift_congr V.roof_eq,lintegral_congr_ae
    (V.roof_eq.mono fun _ h => congrArg ENNReal.ofReal h),hm] at he
  exact he

/-- Unstable height.
Add the origin shift to the unrestricted stable height. -/
def unstableHeight (z : Z) := z.2 + T.B.shift z.1.1 (V.π z.1.2)

/-- Preceding unstable height.
The stable return and both shifts combine into one unstable return. -/
theorem previous_height :
    ∀ᵐ z ∂V.E.m.prod (volume : Measure ℝ),
      V.unstableHeight (V.D.step.symm z) = V.unstableHeight z + V.previousTime z.1.2 := by
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have hr := (V.preserves.symm V.D.R).quasiMeasurePreserving.ae V.roof_eq
  have hall := (V.backward_eq.and hr).and (hs.quasiMeasurePreserving.ae V.full)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with z hz
  obtain ⟨⟨hb,he⟩,hg⟩ := hz
  change V.D.R.symm z.1 = backward T.B z.1 at hb
  change V.D.r (V.D.R.symm z.1) = T.B.timeS (V.D.R.symm z.1).1 at he
  change z.2 + V.D.r (V.D.R.symm z.1) +
    T.B.shift (V.D.R.symm z.1).1 (V.π (V.D.R.symm z.1).2) =
      z.2 + T.B.shift z.1.1 (V.π z.1.2) + V.previousTime z.1.2
  rw [he,hb]
  have e := V.preceding_eq 1 z.1 hg
  simp only [preceding,elapsed,add_zero,iterate_one] at e
  linarith

/-- Successive unstable heights.
Take all integer translates of the same full measure set. -/
theorem height_steps : ∀ᵐ z ∂V.towerMeasure, ∀ i : ℤ,
    V.unstableHeight (V.D.atOrigin i z) =
      V.unstableHeight (V.D.atOrigin (i+1) z) +
        V.previousTime (V.D.atOrigin (i+1) z).1.2 := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  apply Measure.smul_absolutelyContinuous.ae_le
  apply ae_restrict_of_ae
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(V.D.origin_preserves V.preserves (i+1)).quasiMeasurePreserving.ae
    V.previous_height] with z hz
  simpa only [V.D.origin_next,MeasurableEquiv.symm_apply_apply] using hz

/-- Unique unstable interval.
One full measure set works for all real translations of height. -/
theorem unique_interval : ∀ᵐ z ∂V.towerMeasure, ∀ v : ℝ, ∃! i : ℤ,
    V.unstableHeight (V.D.atOrigin i z) - v ∈
      Ico (-V.previousTime (V.D.atOrigin i z).1.2) 0 := by
  filter_upwards [V.height_steps] with z hz
  intro v
  let f (i : ℤ) := V.unstableHeight (V.D.atOrigin (i-1) z) - v
  have he (i : ℤ) : f i = f (i+1) + V.previousTime (V.D.atOrigin i z).1.2 := by
    simp only [f,add_sub_cancel_right]
    have h := hz (i-1)
    rw [sub_add_cancel] at h
    linarith
  have hc : ∀ i, f (i+1) + T.c ≤ f i := fun i =>
    (add_le_add le_rfl (show T.c ≤ V.previousTime (V.D.atOrigin i z).1.2
      from T.lowerU _ _)).trans (he i).symm.le
  apply (existsUnique_congr (p := fun i => 0 ≤ f i ∧ f (i+1) < 0) ?_).mp
    (Suspension.crossing T.positive hc)
  intro i
  rw [he i]
  simp only [f,add_sub_cancel_right,mem_Ico]
  exact and_congr_left' (by constructor <;> intro h <;> linarith)

end
end Realization
end YoungStructure
end Flows.Framework
