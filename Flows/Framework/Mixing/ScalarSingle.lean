module

public import Flows.Framework.Mixing.ScalarPair
public import Flows.Framework.Mixing.Main

/-! # Single unstable plaques with complex densities and tests -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M} {L : ℝ}

/-- Complex flow test.
The space and time Lipschitz bounds use one common constant. -/
structure ComplexFlowTest (ψ : BorelFlow M) (L : ℝ) (g : M → ℂ) : Prop where
  constant : 1 ≤ L
  bound : ∀ p, ‖g p‖ ≤ 1
  space : ∀ p q, ‖g p - g q‖ ≤ L * dist p q
  time : ∀ p s, ‖g (ψ.act s p) - g p‖ ≤ L * |s|

/-- Coordinate flow tests.
The component estimates include both space and time. -/
theorem ComplexFlowTest.parts {g : M → ℂ} (hg : ComplexFlowTest ψ L g) :
    FlowTest ψ L (fun p => (g p).re) ∧ FlowTest ψ L (fun p => (g p).im) := by
  refine ⟨⟨hg.constant,fun p => (Complex.abs_re_le_norm _).trans (hg.bound p),?_,?_⟩,
    ⟨hg.constant,fun p => (Complex.abs_im_le_norm _).trans (hg.bound p),?_,?_⟩⟩
  · intro p q
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hg.space p q)
  · intro p s
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hg.time p s)
  · intro p q
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hg.space p q)
  · intro p s
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hg.time p s)

namespace YoungStructure.Realization
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {Z : Set X} {C c γ D β α₀ α : ℝ}

/-- Complex single-plaque estimate.
Fix the exponent before the past, density and flow test. -/
theorem single_plaque_complex (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α₀)
    (ht : T.ExponentialTail) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ (y : Y) (F : X → ℂ) (N : ℝ), HolderControl F α N →
      ∀ L g, ComplexFlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
        ‖(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
          (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)‖ ≤
            P * L * Real.exp (-d*t) * N := by
  let _ := T.future.1
  let _ := T.phase_borel
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨P,d,hP,hd,h⟩ := (V.main H hD ht).2.2 α ha ha'
  refine ⟨4*P,d,by positivity,hd,?_⟩
  intro y F N hf L g hg t ht'
  have hu : HolderControl g 1 L := ⟨zero_le_one.trans hg.constant,
    fun p => (hg.bound p).trans hg.constant,fun p q => by rw [Real.rpow_one]; exact hg.space p q⟩
  have hi := hf.integrable (μ := T.ν) ha
  have hj := hu.integrable (μ := V.phaseMeasure) one_pos
  have hm : Measurable (fun x => g (ψ.act t (T.u (x,y)))) :=
    ((hu.continuous one_pos).measurable.comp (ψ.time t)).comp
      (T.unstable_origin.comp (measurable_id.prodMk measurable_const))
  have hp : Integrable (fun x => ‖F x‖ * ‖g (ψ.act t (T.u (x,y)))‖) T.ν := by
    refine (hi.norm.mul_const L).mono'
      (((hf.continuous ha).measurable.norm.mul hm.norm).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hu.bound _) (norm_nonneg _)
  obtain ⟨hr,hi'⟩ := bilinear_parts (hf.continuous ha).measurable hm hp
  have he (u : X → ℝ) (v : M → ℝ) (a : HolderControl u α N) (b : FlowTest ψ L v) :=
    h y u N a.nonneg (fun x => by simpa using a.bound x)
      (fun x z => by simpa using a.variation x z) L v b t ht'
  refine (bilinear_bound (K := P*L*Real.exp (-d*t)*N) hr hi' ?_ ?_ ?_ ?_).trans_eq (by ring)
  · rw [(integral_parts hi).1,(integral_parts hj).1]
    exact he _ _ hf.components.1 hg.parts.1
  · rw [(integral_parts hi).2,(integral_parts hj).2]
    exact he _ _ hf.components.2 hg.parts.2
  · rw [(integral_parts hi).1,(integral_parts hj).2]
    exact he _ _ hf.components.1 hg.parts.2
  · rw [(integral_parts hi).2,(integral_parts hj).1]
    exact he _ _ hf.components.2 hg.parts.1

end YoungStructure.Realization
end
end Flows.Framework
