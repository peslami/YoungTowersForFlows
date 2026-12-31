import Flows.Billiards3D.Coding.ShiftMeasure
/-! # A Borel bijection onto a two-sided invariant conull set -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

def names (hT : T.FiniteHorizon) (x : base T) := code hT x.val

theorem embedded (hT : T.FiniteHorizon) : MeasurableEmbedding (names hT) := by
  have := (base_meas hT).standardBorel
  exact ((code_meas hT).comp measurable_subtype_coe).measurableEmbedding
    (fun x y h => Subtype.ext (code_inj hT x.property y.property h))

def model (hT : T.FiniteHorizon) : base T ≃ᵐ range (names hT) :=
  (embedded hT).equivRange

theorem model_apply (hT : T.FiniteHorizon) (x : base T) :
    (model hT x).val = code hT x.val := by rw [model,MeasurableEmbedding.equivRange_apply]; rfl

theorem model_ae (hT : T.FiniteHorizon) :
    ∀ᵐ s ∂mass hT, s ∈ range (names hT) := by
  apply (ae_map_iff (code_meas hT).aemeasurable (embedded hT).measurableSet_range).mpr
  exact (base_ae hT).mono fun x hx => ⟨⟨x,hx⟩,rfl⟩

def center (w : Orbit T) (j : ℤ) := tshift (-(w.ball j).2) (w.col j)

theorem center_mem (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) :
    center w j ∈ base T := by
  refine ⟨(clear_iff hT _).mpr ⟨(w.shift j).translate (-(w.ball j).2),?_⟩,
    mem_iUnion.mpr ⟨(w.ball j).1,?_⟩⟩
  · change tshift _ (w.col (j+0)) = _
    rw [add_zero]
    rfl
  · have ho : w.col j ∈ T.onO ((w.ball j).1,(w.ball j).2) := w.sphere _
    simpa only [center,add_neg_cancel] using Visibility.on_lift ho (-(w.ball j).2)

theorem model_step (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) :
    (model hT ⟨center w j,center_mem hT w j⟩).val = fun i => code hT (w.col 0) (i+j) := by
  rw [model_apply]
  change code hT (center w j) = _
  rw [center,code_translate,code_shift hT]

theorem invariant (hT : T.FiniteHorizon) {s : ℤ → Alphabet T}
    (hs : s ∈ range (names hT)) (j : ℤ) :
    (fun i => s (i+j)) ∈ range (names hT) := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := hs
  obtain ⟨w,rfl⟩ := (clear_iff hT x).mp hx.1
  refine ⟨⟨center w j,center_mem hT w j⟩,?_⟩
  exact (model_apply hT _).symm.trans (model_step hT w j)

end Flows.Billiards3D.Section.Polygon.Coding
end
