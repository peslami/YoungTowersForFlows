module

public import Flows.Framework.Suspension.BlockRectangle

/-! # The signed formula in a grouped realization

The section for a single return need not have a positive clock.
The block lower bound ensures positivity of the original mean.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}
namespace BlockData
variable {D : BlockData ψ X Y ι} {R : X × Y → X × Y} {ν : Measure Y}
    {m : Measure (X × Y)} {H : X × Y → ℝ}
    (h : RectangleLaw D.B D.F D.A R D.ν ν m H)
    {k : ℕ} {hk : 0 < k} {d : D.Bounds k} (V : (D.group hk d).Realization)
include h

include V in
/-- Original mean. Normalize with the original
future measure and the signed stable time. -/
theorem rectangle_mean : 0 < ∫ x, D.B.timeS x ∂D.ν := by
  let _ := D.countable
  have hf : m.fst = D.ν := h.fst.map_eq
  have hm : m univ ≠ 0 := by
    simpa using (h.fst.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans_ne
      (D.mass.trans_ne one_ne_zero)
  have hi : Integrable D.B.timeS m.fst := hf.symm ▸ D.integrable
  rw [← hf]
  exact (grouped_normalization (rectangle_projection h V) hm h.invariant h.factor
    D.timeS hi hk (rectangle_positive (d := d) h)).1

/-- For Lemma 2.6. Signed rectangle integral. The test is bounded
and measurable. The normalized integral uses a single departure
and the original future marginal for every grouped realization. -/
theorem rectangle_integral {g : M → ℝ} {L : ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ x, g x ∂V.phaseMeasure) =
      (∫ x, D.B.timeS x ∂D.ν)⁻¹ *
        ∫ p, ψ.segment g (D.b p) (D.B.timeS p.1) ∂m := by
  let _ := D.countable
  let _ : IsFiniteMeasure V.E.m :=
    ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hf : m.fst = D.ν := h.fst.map_eq
  have hi : Integrable D.B.timeS m.fst := hf.symm ▸ D.integrable
  rw [← hf]
  exact grouped_rectangle (rectangle_projection h V) h.invariant h.factor
    (rectangle_step h) D.stable_origin D.timeS hi hk
    ((rectangle_positive (d := d) h).mono fun _ hp => hp.le) hg hb

end BlockData
end Flows.Framework
