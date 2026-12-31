import Flows.Billiards3D.Coding.Alphabet
/-! # Reading the bilateral code from a lifted state -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

open Classical

theorem alphabet_nonempty (hT : T.FiniteHorizon) : Nonempty (Alphabet T) := by
  have := Table.isProbabilityMeasure_mu hT
  obtain ⟨_,w,_⟩ := (ae_orbit hT).exists
  exact ⟨letter w 0⟩

/-- Outside the regular set a single constant word suffices. -/
def code (hT : T.FiniteHorizon) (x : X) : ℤ → Alphabet T :=
  if h : x ∈ clearBoth T then letter ((clear_iff hT x).mp h).choose
  else fun _ => Classical.choice (alphabet_nonempty hT)

theorem code_col (hT : T.FiniteHorizon) (w : Orbit T) :
    code hT (w.col 0) = letter w := by
  have h : w.col 0 ∈ clearBoth T := (clear_iff hT _).mpr ⟨w,rfl⟩
  rw [code,dite_eq_left h]
  congr 1
  apply eq_of_section_state hT
  rw [Orbit.shifted _ hT,w.shifted hT,((clear_iff hT _).mp h).choose_spec]

theorem code_translate (hT : T.FiniteHorizon) (z : Fin 3 → ℤ) (x : X) :
    code hT (tshift z x) = code hT x := by
  by_cases h : x ∈ clearBoth T
  · obtain ⟨w,rfl⟩ := (clear_iff hT _).mp h
    change code hT ((w.translate z).col 0) = _
    rw [code_col,code_col]
    exact funext (fun i => letter_translate w i z)
  have hz : tshift z x ∉ clearBoth T := by
    intro hh
    obtain ⟨w,hw⟩ := (clear_iff hT _).mp hh
    apply h
    refine (clear_iff hT _).mpr ⟨w.translate (-z),?_⟩
    change tshift (-z) (w.col 0) = _
    rw [hw]
    simp [tshift,add_assoc,← lattice_add,lattice_zero]
  rw [code,dite_eq_right hz,code,dite_eq_right h]

theorem code_shift (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) :
    code hT (w.col j) = fun i => code hT (w.col 0) (i+j) := by
  have e : w.col j = (w.shift j).col 0 := by simp [Orbit.shift]
  rw [e,code_col,code_col]
  exact funext fun i => by rw [letter_shift,add_comm]

def readCol (T : Table) (i : ℤ) := flow0 (-offset T) ∘ sectionIterate T i ∘ flow0 (offset T)

theorem read_measurable (T : Table) (i : ℤ) : Measurable (readCol T i) :=
  (continuous_flow0 _).measurable.comp ((sectionIterate_meas T i).comp (continuous_flow0 _).measurable)

theorem read_col (hT : T.FiniteHorizon) (w : Orbit T) (i : ℤ) :
    readCol T i (w.col 0) = w.col i := by
  simp only [readCol,Function.comp_apply]
  rw [← w.shifted hT,sectionIterate_eq hT,w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero']

theorem read_letter (hT : T.FiniteHorizon) (i : ℤ) (a : Alphabet T) :
    clearBoth T ∩ {x | code hT x i = a} =
      clearBoth T ∩ ⋃ z : Fin 3 → ℤ,
        (readCol T i ⁻¹' T.onO (a.val.1,z)) ∩
        (readCol T (i+1) ⁻¹' T.onO (a.val.2.1,a.val.2.2+z)) := by
  ext x
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_right fun hx => ?_
  obtain ⟨w,rfl⟩ := (clear_iff hT _).mp hx
  rw [mem_ofPred,code_col]
  constructor
  · rintro rfl
    refine mem_iUnion.mpr ⟨(w.ball i).2,?_⟩
    simp only [mem_inter_iff,mem_preimage,read_col hT,letter,mark,latticeIncrement,sub_add_cancel]
    exact ⟨w.sphere _,w.sphere _⟩
  intro h
  obtain ⟨z,hz⟩ := mem_iUnion.mp h
  rw [mem_inter_iff,mem_preimage,mem_preimage,read_col hT,read_col hT] at hz
  have e₁ : w.ball i = (a.val.1,z) := Table.obstacle_unique (w.sphere i) hz.1
  have e₂ : w.ball (i+1) = (a.val.2.1,a.val.2.2+z) := Table.obstacle_unique (w.sphere (i+1)) hz.2
  apply Subtype.ext
  simp [letter,mark,latticeIncrement,e₁,e₂]

theorem code_meas (hT : T.FiniteHorizon) : Measurable (code hT) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable'
  intro a
  change MeasurableSet {x | code hT x i = a}
  have hsplit (A B : Set (X)) : A = B ∩ A ∪ Bᶜ ∩ A := by ext; simp; tauto
  rw [hsplit {x | code hT x i = a} (clearBoth T), read_letter hT]
  apply MeasurableSet.union
  · exact (clear_meas hT).inter (MeasurableSet.iUnion fun _ =>
      ((Table.measurableSet_onO _).preimage (read_measurable T i)).inter
        ((Table.measurableSet_onO _).preimage (read_measurable T (i+1))))
  · have he : (clearBoth T)ᶜ ∩ {x | code hT x i = a} =
        (clearBoth T)ᶜ ∩ { _p : X | Classical.choice (alphabet_nonempty hT) = a } := by
      ext x
      exact and_congr_right fun hx => by simp [code,show x ∉ clearBoth T from hx]
    rw [he]
    exact (clear_meas hT).compl.inter (MeasurableSet.const _)

end Flows.Billiards3D.Section.Polygon.Coding
end
