module

public import Flows.Framework.Criteria.ContactGauge
public import Flows.Framework.Criteria.ProjectedMeasures

/-! # The anchored triple measures -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}

open ProbabilityTheory
variable {σ : X → Measure X} {s : X → Y → ℝ}

/-- Endpoint data on a box.
At fixed anchor integrate the other future against its
specified measure and the two pasts against the product
of normalized restrictions. -/
structure Endpoints (s : X → Y → ℝ) (ν : Measure X) (m : Measure Y)
    (d : X → X → Y → ℝ) (C c b ρ : ℝ) (P : Set X × Set Y) (σ : X → Measure X) : Prop where
  measurable : ∀ A, MeasurableSet A → Measurable fun z : P.1 => σ z.1 A
  mass : ∀ᵐ z ∂ν.restrict P.1, σ z univ = 1
  supported : ∀ᵐ z ∂ν.restrict P.1, ∀ᵐ x ∂σ z, x ∈ P.1
  near : ∀ᵐ z ∂ν.restrict P.1, ∀ y ∈ P.2, ∀ᵐ x ∂σ z, b*d z x y ≤ C*ρ
  large : ∀ᵐ z ∂ν.restrict P.1, ENNReal.ofReal c ≤
    ((σ z).prod ((pastMeasure m P.2).prod (pastMeasure m P.2)))
      {p | c*ρ ≤ |displacement s z p.1 p.2.1 p.2.2|}
  endpoint : ∀ A, MeasurableSet A → (∫⁻ z in P.1, σ z A ∂ν) ≤ ENNReal.ofReal C * ν A

/-- Unit factor.
The anchor itself is the first endpoint. -/
def triple (z x : X) : Triple X := (z,x,⟨1,le_rfl⟩)

/-- Insertion of the anchor.
The added coordinates are constant for a fixed anchor. -/
theorem triple_measurable (z : X) : Measurable (triple z) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

namespace Endpoints
variable (h : Endpoints s ν m d C c b ρ P σ)
include h

/-- Endpoint kernel.
Extend by zero off the box and discard the exceptional
anchors where the given measure lacks unit mass. -/
def kernel (hP : MeasurableSet P.1) : Kernel X X := by
  classical
  let f := fun z : P.1 => if σ z.val univ = 1 then σ z.val else 0
  have hm : Measurable f := by
    have hs := Measure.measurable_of_measurable_coe (fun z : P.1 => σ z.val) h.measurable
    exact Measurable.ite ((h.measurable univ MeasurableSet.univ) (measurableSet_singleton 1))
      hs measurable_const
  exact ⟨fun z => if hz : z ∈ P.1 then f ⟨z,hz⟩ else 0,
    hm.dite (g := fun _ => 0) measurable_const hP⟩

/-- Finite kernel.
At every anchor the extension has mass at most one. -/
theorem finite (hP : MeasurableSet P.1) : IsFiniteKernel (h.kernel hP) := by
  classical
  refine ⟨1,ENNReal.one_lt_top,fun z => ?_⟩
  change (if _ : z ∈ P.1 then (if σ z univ = 1 then σ z else 0) else 0) univ ≤ 1
  split_ifs <;> simp_all

/-- Triple measures.
Push the endpoint kernel forward by the insertion map. -/
def measures (hP : MeasurableSet P.1) : TripleMeasures X :=
  fun z => (h.kernel hP z).map (triple z)

/-- Measurability in the anchor.
Take the section of a single Borel set in the two futures. -/
theorem measurable_triples (hP : MeasurableSet P.1) (A : Set (Triple X)) (ha : MeasurableSet A) :
    Measurable fun z => h.measures hP z A := by
  let _ := h.finite hP
  have hf : Measurable (uncurry (triple (X := X))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  simp only [measures,Measure.map_apply (triple_measurable _) ha]
  exact (h.kernel hP).measurable_kernel_prodMk_left (hf ha)

/-- Agreement at regular anchors.
The extension preserves all the original measures on a
single full set in the first box coordinate. -/
theorem agreement (hP : MeasurableSet P.1) :
    ∀ᵐ z ∂ν.restrict P.1, h.measures hP z = (σ z).map (triple z) := by
  filter_upwards [h.mass,ae_restrict_mem hP] with z hz hp
  classical
  unfold measures
  congr 1
  change (if _ : z ∈ P.1 then (if σ z univ = 1 then σ z else 0) else 0) = σ z
  simp [hz,hp]

end Endpoints

end
end Flows.Framework.Contact
