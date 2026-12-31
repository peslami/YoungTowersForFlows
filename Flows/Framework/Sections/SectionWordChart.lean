module

public import Flows.Framework.Sections.SectionRetained

/-! # A return chart on the supported section product -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}

namespace Kept
variable (k : D.Kept f ν)

/-- Common future map. Invert the disjoint union
of supported inverse branches and use the identity off the strips. -/
def advance (x : ν.support) : ν.support := extend (uncurry k.back) Prod.snd id x

/-- Number of section hits. A zero outside the
strips is only a measurable extension. -/
def length (x : ν.support) : ℕ :=
  extend (uncurry k.back) (fun p => p.1.val.1+1) (fun _ => 0) x

/-- Measurability. Both functions are obtained by
extension from the same Borel image. -/
theorem measurable : Measurable k.advance ∧ Measurable k.length :=
  ⟨k.embedding.measurable_extend measurable_snd measurable_id,
    k.embedding.measurable_extend ((measurable_of_countable
      (fun i : D.Positive f ν => i.val.1+1)).comp measurable_fst) measurable_const⟩

omit [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] in
/-- Return on one branch. Recover both the terminal
future and the specified return index. -/
theorem recover (i : D.Positive f ν) (x : ν.support) :
    k.advance (k.back i x) = x ∧ k.length (k.back i x) = i.val.1+1 :=
  ⟨k.unique.extend_apply Prod.snd id (i,x),
    k.unique.extend_apply (fun p => p.1.val.1+1) (fun _ => 0) (i,x)⟩

/-- Borel strips. Each restricted inverse branch is a
measurable embedding. -/
theorem back_borel (i : D.Positive f ν) : MeasurableEmbedding (k.back i) := by
  let _ := (Measure.isClosed_support (μ := ν)).measurableSet.standardBorel
  have hm : MeasurableEmbedding (fun x : ν.support => (i,x)) :=
    (measurable_const.prodMk measurable_id).measurableEmbedding fun _ _ he => (Prod.mk.inj he).2
  exact k.embedding.comp hm

end Kept

omit [BorelSpace X] [StandardBorelSpace X] in
/-- Nonempty support. The future marginal has unit mass. -/
theorem Equivalent.nonempty (h : D.Equivalent μ ν m) : Nonempty ν.support := by
  let _ : NeZero ν := ⟨fun hz => by simpa [hz] using h.future⟩
  obtain ⟨x,hx⟩ := (show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).exists
  exact ⟨⟨x,hx⟩⟩

omit [SecondCountableTopology X] [StandardBorelSpace X] in
/-- Restricted product embedding. Restrict only the
future coordinate and leave the past unchanged. -/
theorem Equivalent.embedding (h : D.Equivalent μ ν m) :
    MeasurableEmbedding (D.point ∘ Prod.map (Subtype.val : ν.support → X) (id : Y → Y)) :=
  h.chart.comp ((MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).prodMap
    MeasurableEmbedding.id)

namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)

/-- Chart of the first return on the support. Its
point is the original product point and its inverse extends measurably off
the supported rectangle. -/
def chart (k : D.Kept P.f ν) (h : D.Equivalent μ ν m) :
    ReturnChart P ν.support Y (D.Positive P.f ν) where
  point := D.point ∘ Prod.map Subtype.val id
  coords := extend (D.point ∘ Prod.map Subtype.val id) id
    (fun _ => (Classical.choice h.nonempty,D.base.2))
  left p := h.embedding.injective.extend_apply _ _ p
  chart := h.embedding.measurable
  inverse := h.embedding.measurable_extend measurable_id measurable_const
  strip := k.piece
  F := k.advance
  e i := (k.word i).past
  n := k.length
  length i := i.val.1+1
  index := k.measurable.2
  positive _ := Nat.succ_pos _
  constant i _ hx := by
    obtain ⟨x,rfl⟩ := hx
    exact (k.recover i x).2
  branch i _ hx y := by
    obtain ⟨x,rfl⟩ := hx
    rw [(k.recover i x).1]
    exact (k.word i).hit x y

/-- Range of the chart. The past coordinate is never
restricted. -/
theorem range_chart : range (k.chart h).point = D.point '' (ν.support ×ˢ univ) := by
  ext s
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(x.val,y),⟨x.property,mem_univ _⟩,rfl⟩
  rintro ⟨⟨x,y⟩,⟨hx,_⟩,rfl⟩
  exact ⟨(⟨x,hx⟩,y),rfl⟩

/-- Minimality. All represented visits are first
returns to the supported section product. -/
theorem first_hit (i : D.Positive P.f ν) (x : ν.support) (hx : x ∈ (k.chart h).strip i)
    (y : Y) : IsLeast {j : ℕ | 0 < j ∧
      P.f^[j] ((k.chart h).point (x,y)) ∈ range (k.chart h).point} ((k.chart h).length i) := by
  obtain ⟨z,rfl⟩ := hx
  rw [k.range_chart h]
  exact (k.word i).retained z y

end Kept
end Product
end SectionAgreement
end Flows.Framework
