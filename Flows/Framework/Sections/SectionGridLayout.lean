module

public import Flows.Framework.Sections.SectionGridBand

/-! # The normalized product layout -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)

open Real MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Flows.Framework.SectionGrid
open Sizes
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {S : Surface M} {A : Region S}
    {d : ℕ} {K κ e b δ c D C ρ s N β r a : ℝ}
    {U : CoordinatesMap d S K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J} {H : A.I × A.J → ℝ}

namespace Region

omit [MetricSpace M] in
/-- Removing the bounded density. -/
theorem Density.exceptional (h : A.Density H D) (hd : 1 ≤ D)
    {E : Set (A.I × A.J)} (hm : MeasurableSet E) :
    (A.first.prod A.second) E ≤ ENNReal.ofReal D * A.mass E := by
  have hp := zero_lt_one.trans_le hd
  have hn : ENNReal.ofReal D⁻¹ * (A.first.prod A.second) E ≤ A.mass E := by
    rw [h.2.2.2.2,withDensity_apply _ hm,← setLIntegral_const]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (h.2.2.2.1 _).1
  have hh := mul_le_mul_right hn (ENNReal.ofReal D)
  rwa [← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,
    one_mul] at hh

namespace Division
variable {L : ℝ}
variable (T : A.Division U κ (side β r) (width β r) (lower β r) c D (upper β r) (N*r^s))

/-- The retained pair of label sets. -/
def box (i : T.ι) := (T.I i,T.J i)

/-- Uncovered points and neighboring products. -/
theorem losses (h : Band κ β) (hr : 0 < r) (hu : r ≤ 1) :
    (⋃ P ∈ range T.box, P.1 ×ˢ P.2)ᶜ ⊆ T.exceptional ∧
      Contact.edge (range T.box) A.distance (width β r) (β/4) r ⊆ T.exceptional := by
  constructor
  · intro p hp
    apply T.cover
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hp (mem_iUnion₂.mpr ⟨_,mem_range_self i,hi⟩)
  rintro ⟨x,y⟩ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hne,hx,z,hz,hd⟩
  have hb : 0 < width β r := rpow_pos_of_pos hr _
  rw [← (h.error hr hu).2.2,mul_div_cancel_left₀ _ hb.ne'] at hd
  exact T.close i j (fun h => hne (congrArg _ h)) _ hx (z,y) hz hd

/-- All geometric bounds at a fixed scale. -/
theorem layout (hS : admissible S ⊆ carrier S) (h : Band κ β) (hr : 0 < r) (hu : r ≤ 1)
    (hq : A.Density H L) (hL : 1 ≤ L) (hE : L*N ≤ C)
    (hC : pastFactor (10*K^2) ≤ C)
    (hD : d*(10*K^2)^2 + (2*d+1)*(10*K^2) ≤ C) :
    Contact.Layout A.shift A.first A.second A.distance C s (β/4) r (width β r) (range T.box) := by
  have hb : 0 < width β r := rpow_pos_of_pos hr _
  have he : 0 < side β r := rpow_pos_of_pos hr _
  have he₀ := zero_lt_one.trans_le hL
  have hh := (hq.exceptional hL T.measurable).trans (mul_le_mul_right T.mass _)
  rw [← ENNReal.ofReal_mul he₀.le,← mul_assoc] at hh
  have hε := hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE
    (by positivity)))
  obtain ⟨hu',hb'⟩ := T.losses h hr hu
  refine ⟨hb,countable_range _,?_,?_,?_,(measure_mono hu').trans hε,(measure_mono hb').trans hε,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨(T.ready i).fst,(T.ready i).snd⟩
  · rintro _ ⟨i,rfl⟩
    have hx := (T.ready i).future.positive
    have hy := (T.ready i).past.positive
    rw [Measure.restrict_apply_univ] at hx hy
    exact ⟨hx,hy⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact T.disjoint (fun h => hij (congrArg T.box h))
  · rintro _ ⟨i,rfl⟩ x hx z hz y hy w hw
    obtain ⟨h₁,h₂,_⟩ := h.error hr hu
    exact ((T.ready i).comparison hS he hb (h.powers hr hu).2 (h₁.trans h₂) h₂
      hC hD (x:=x) (z:=z) hx hz hy hw).1
  rintro _ ⟨i,rfl⟩ x hx z hz y hy w hw
  obtain ⟨h₁,h₂,_⟩ := h.error hr hu
  exact ((T.ready i).comparison hS he hb (h.powers hr hu).2 (h₁.trans h₂) h₂
    hC hD (x:=x) (z:=z) hx hz hy hw).2

end Division
end Region
end Flows.Framework.SectionGrid
end
