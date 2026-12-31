module

public import Flows.Framework.ReturnMaps.UniqueCore

/-! # A full set of futures for the plaque laws -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.PlaqueJacobian
noncomputable section
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
    {ν : ι → Measure X} {J H : ι → X → ℝ}

/-- Unambiguous domain.
The domain is stable under both the forward map and every inverse branch. -/
structure Core (B : BranchData X Y ι) (F : X → X) (A : ι → Set X) (μ : Measure X) where
  carrier : Set X
  measurable : MeasurableSet carrier
  full : ∀ᵐ x ∂μ, x ∈ carrier
  inside : carrier ⊆ futures F A
  unique : ∀ x ∈ carrier, ∃! i, x ∈ A i
  forward : MapsTo F carrier carrier
  backward : ∀ i, MapsTo (B.inverse i) carrier carrier

/-- A common domain.
The inverse weights are positive on the entire future space.
No invariant normalization is needed to discard the exceptional futures. -/
theorem exists_core [Countable ι] (g : PlaqueJacobian B F A μ ν J H) :
    Nonempty (Core B F A μ) := by
  obtain ⟨D,hd,hf,hi,hu,hs,hb,_⟩ := g.reference.unique_futures (fun _ _ => Real.exp_pos _)
  exact ⟨⟨D,hd,hf,hi,hu,hs,hb⟩⟩

namespace Core
variable (U : Core B F A μ)

/-- Restricted branches.
The stable coordinates and their clock are unchanged. -/
def branches : BranchData U.carrier Y ι where
  inverse i x := ⟨B.inverse i x.val,U.backward i x.property⟩
  stable := B.stable
  shift x := B.shift x.val
  timeS x := B.timeS x.val
  timeU := B.timeU

/-- Restricted future map. -/
def shift (x : U.carrier) : U.carrier := ⟨F x.val,U.forward x.property⟩

/-- Restricted strip. -/
def strip (i : ι) : Set U.carrier := Subtype.val ⁻¹' A i

/-- Restricted section chart.
Only the future coordinate is restricted. -/
def chart {S : Type*} (p : X × Y → S) (z : U.carrier × Y) := p (z.1.val,z.2)

/-- Unique strip.
Every future has just one departure, including all iterates. -/
theorem unique_strip : futures.UniqueStrip U.shift U.strip :=
  fun x _ _ _ hi hj => (U.unique x.val x.property).unique hi hj

/-- No further exclusions.
Taking the domain of infinite returns again retains the whole carrier. -/
theorem futures_eq : futures U.shift U.strip = univ := by
  refine eq_univ_of_forall fun x n => ?_
  let z := U.shift^[n] x
  obtain ⟨i,hi,_⟩ := U.unique z.val z.property
  exact mem_iUnion.mpr ⟨i,hi⟩

/-- Inclusion under dominated measures.
The original measure is recovered under inclusion without rescaling. -/
theorem inclusion_of_ac {m : Measure X} (hm : m ≪ μ) :
    MeasurePreserving (Subtype.val : U.carrier → X) (m.comap Subtype.val) m := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [(MeasurableEmbedding.subtype_coe U.measurable).map_comap,
    Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem (hm.ae_le U.full)]

/-- Reference inclusion.
Restriction leaves the original plaque integrals unchanged. -/
theorem inclusion :
    MeasurePreserving (Subtype.val : U.carrier → X) (μ.comap Subtype.val) μ :=
  U.inclusion_of_ac Measure.AbsolutelyContinuous.rfl

/-- Image plaque inclusion.
The holonomy identity transfers the same full domain to every image plaque. -/
theorem image_inclusion (g : PlaqueJacobian B F A μ ν J H) (i : ι) :
    MeasurePreserving (Subtype.val : U.carrier → X) ((ν i).comap Subtype.val) (ν i) := by
  apply U.inclusion_of_ac
  rw [g.holonomy]
  exact withDensity_absolutelyContinuous _ _

end Core
end
end Flows.Framework.PlaqueJacobian
