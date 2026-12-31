module

public import Flows.Framework.Cancellation.BoxCovariance

/-! # Two pasts for each witness triple -/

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
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
open EndpointBounds
variable {G : Boxes.Data X Y} {b ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ b β r ρ (σ P))

section
variable {E : Type*} [MeasurableSpace E] {m : Measure E} {S : Set E}

/-- Two pasts in one section.
Take the product of two normalized restrictions and
restore one factor of the section mass. -/
def sectionSquare (m : Measure E) (S : Set E) :=
  m S • (pastMeasure m S).prod (pastMeasure m S)

/-- Both projections of the section square.
Integrating out either variable leaves one unnormalized
restriction. -/
theorem sectionSquare_map [IsFiniteMeasure m] (hp : 0 < m S) (j : Bool) :
    (sectionSquare m S).map (if j then Prod.snd else Prod.fst) = m.restrict S := by
  let n := pastMeasure m S
  have hn : n univ = 1 := past_mass hp
  let _ : IsFiniteMeasure n := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  have hm : Measurable (if j then (Prod.snd : E × E → E) else Prod.fst) := by
    cases j <;> simp <;> fun_prop
  have he : (n.prod n).map (if j then Prod.snd else Prod.fst) = n := by
    ext A ha
    rw [Measure.map_apply hm ha]
    cases j
    · rw [show (if false then Prod.snd else (Prod.fst : E × E → E)) ⁻¹' A = A ×ˢ univ by ext; simp]
      rw [Measure.prod_prod,hn,mul_one]
    rw [show (if true then Prod.snd else (Prod.fst : E × E → E)) ⁻¹' A = univ ×ˢ A by ext; simp]
    rw [Measure.prod_prod,hn,one_mul]
  rw [sectionSquare,Measure.map_smul _ hm.aemeasurable,he]
  unfold n pastMeasure
  rw [smul_smul,ENNReal.mul_inv_cancel hp.ne' (measure_ne_top _ _),one_smul]

/-- Finite section square.
The first projection preserves total mass. -/
theorem sectionSquare_finite [IsFiniteMeasure m] (hp : 0 < m S) :
    IsFiniteMeasure (sectionSquare m S) := by
  have he : (sectionSquare m S).map Prod.fst = m.restrict S := sectionSquare_map hp false
  apply (Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [he]
  infer_instance
end

/-- Projection of the two-past data.
Retain all futures and the factor when choosing a past. -/
def witnessSide (j : Bool) :
    (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) → (X × Triple X) × (ℕ → ι) :=
  Prod.map id (if j then Prod.snd else Prod.fst)

omit [MetricSpace X] in
/-- Measurable projections.
The past is one of the two coordinate projections. -/
theorem measurable_witnessSide (j : Bool) :
    Measurable (witnessSide (X := X) (ι := ι) j) := by
  cases j <;> simp [witnessSide] <;> fun_prop

/-- Two-past witness measure.
The original future and the triple have the same joint
measure as in the pair estimate. Both pasts belong to the
same section. -/
def witnessSquare (w : X → ℝ≥0∞) := Measure.sum fun P : G.boxes =>
  ((h P).estimates.joint (hZ.inter (hg.measurable P.val P.property).1) w).prod
    (sectionSquare V.E.m.snd (V.π ⁻¹' P.val.2))

/-- Each side has the original witness measure.
Project before summing over the shared boxes. -/
theorem witnessSquare_map (w : X → ℝ≥0∞) (j : Bool) :
    (V.witnessSquare hg hZ h w).map (witnessSide j) = V.witnessMeasure hg hZ h w := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [witnessSquare,Measure.map_sum (measurable_witnessSide j).aemeasurable,witnessMeasure]
  congr 1
  funext P
  have hp := (hg.positive P.val P.property).2
  rw [stableMeasure,Measure.map_apply V.measurable (hg.measurable P.val P.property).2] at hp
  let _ := sectionSquare_finite hp
  have hm : Measurable (if j then (Prod.snd : (ℕ → ι) × (ℕ → ι) → (ℕ → ι)) else Prod.fst) :=
    by cases j <;> simp <;> fun_prop
  rw [witnessSide,← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,
    sectionSquare_map hp]
  rfl

/-- Finiteness of the two-past witness measure.
Apply finiteness on the original variables after projection. -/
theorem witnessSquare_finite (hw : Measurable w) [IsFiniteMeasure (T.ν.withDensity w)] :
    IsFiniteMeasure (V.witnessSquare hg hZ h w) := by
  apply (Measure.isFiniteMeasure_map_iff (measurable_witnessSide false).aemeasurable).mp
  rw [V.witnessSquare_map hg hZ h]
  exact V.witness_finite hg hZ h hw

end
end Flows.Framework.YoungStructure.Realization
