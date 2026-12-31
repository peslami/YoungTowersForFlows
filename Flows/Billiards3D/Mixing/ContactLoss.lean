import Flows.Billiards3D.Mixing.ContactComparison

/-! # Section volume and exceptional sets in the supported product -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {A : Block S} [MetricSpace A.I] {K e b δ C : ℝ}
    {U : Chart S K} {F : Set (Index × Index)}

/-- Exceptional sets on the supported block.
The section set need not be measurable. The comparison uses its
measurable hull before pulling back and removing the density. -/
theorem Block.exceptional [BorelSpace A.I] [SecondCountableTopology A.I]
    [IsFiniteMeasure (flat S)] {H : A.I × A.J → ℝ} {D L : ℝ}
    (h₁ : A.Q1 H D) (hd : 1 ≤ D) (hC : D / (flat S).real A.Q ≤ C)
    {E : Set M} (he : (flat S).real E ≤ L)
    {R : Set (A.first.support × A.J)} (hr : R ⊆ (A.point ∘ A.includePair) ⁻¹' E) :
    ((Support.core A.first).prod A.second) R ≤ ENNReal.ofReal (C * L) := by
  let B := toMeasurable (flat S) E
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  have h := (show MeasurePreserving A.point A.mass
    ((flat S A.Q)⁻¹ • (flat S).restrict A.Q) from
      ⟨A.embedded.measurable,A.mass_map⟩).comp (A.include_mass h₁)
  let G := (A.point ∘ A.includePair) ⁻¹' B
  have hg : MeasurableSet G := h.measurable hm
  have hp := zero_lt_one.trans_le hd
  have hq : 0 < (flat S).real A.Q := ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  have hl := measureReal_nonneg.trans he
  have hu : A.retained H G ≤ ENNReal.ofReal (L / (flat S).real A.Q) := by
    unfold G
    rw [h.measure_preimage hm.nullMeasurableSet,smul_apply,smul_eq_mul,
      Measure.restrict_apply hm,div_eq_mul_inv,ENNReal.ofReal_mul hl,
      ENNReal.ofReal_inv_of_pos hq,ofReal_measureReal,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ (flat S A.Q)⁻¹ from bot_le)
    refine (measure_mono inter_subset_left).trans ?_
    rw [show flat S B = flat S E from measure_toMeasurable _]
    rw [← ofReal_measureReal (μ := flat S) (s := E)]
    exact ENNReal.ofReal_le_ofReal he
  have hn : ENNReal.ofReal D⁻¹ * ((Support.core A.first).prod A.second) G ≤ A.retained H G := by
    rw [retained,withDensity_apply _ hg,← setLIntegral_const]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (h₁.2.2.2.2.2.1 _).1
  have hh := mul_le_mul_right (hn.trans hu) (ENNReal.ofReal D)
  rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,
    one_mul,← ENNReal.ofReal_mul hp.le] at hh
  refine (measure_mono (hr.trans (preimage_mono (subset_toMeasurable _ _)))).trans
    (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [show D*(L / (flat S).real A.Q) = D / (flat S).real A.Q * L by ring]
  exact mul_le_mul_of_nonneg_right hC hl

namespace Tiles.Family
variable (P : Family A U F e b δ)

/-- A box in the supported coordinates. -/
def supportedBox (k : P.Key) : Set A.first.support × Set A.J :=
  (Subtype.val ⁻¹' ((Prod.fst '' A.patch U (base e k.val.1) e) ∩
      P.X k.val.1 ⁻¹' square (corner b k.val.2.1) b),
   (Prod.snd '' A.patch U (base e k.val.1) e) ∩ P.Y k.val.1 ⁻¹' square (corner b k.val.2.2) b)

/-- Membership in the same physical box. -/
theorem supported_mem (k : P.Key) (p : A.first.support × A.J) :
    p ∈ (P.supportedBox k).1 ×ˢ (P.supportedBox k).2 ↔ A.point (A.includePair p) ∈ P.piece k := by
  rw [piece,A.embedded.injective.mem_set_image]
  rfl

/-- Pairwise disjointness on the support. -/
theorem supported_disjoint :
    (range P.supportedBox).PairwiseDisjoint (fun Q => Q.1 ×ˢ Q.2) := by
  rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ hkl
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (P.disjoint (fun h => hkl (congrArg _ h)))
    ((P.supported_mem k p).mp hp) ((P.supported_mem l p).mp hq)

/-- Uncovered points and neighboring boxes. -/
theorem supported_losses {s β r : ℝ} (hs : s < b) (hr : b*s = r^(1-2*β)) :
    (⋃ Q ∈ range P.supportedBox, Q.1 ×ˢ Q.2)ᶜ ⊆
      (A.point ∘ A.includePair) ⁻¹' (A.Q \ P.union) ∧
    Contact.edge (range P.supportedBox) A.plaqueDist b β r ⊆
      (A.point ∘ A.includePair) ⁻¹' P.boundary s := by
  constructor
  · intro p hp
    refine ⟨(A.chart _).property,?_⟩
    intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact hp (mem_iUnion₂.mpr ⟨_,mem_range_self k,(P.supported_mem k p).mpr hk⟩)
  rintro ⟨x,y⟩ ⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,hne,hx,z,hz,hd⟩
  rw [← hr,mul_div_cancel_left₀ _ P.side_pos.ne'] at hd
  exact P.near_boundary hs (fun h => hne (congrArg _ h))
    ((P.supported_mem k (x,y)).mp hx) ((P.supported_mem l (z,y)).mp hz) hd

end Tiles.Family
end Flows.Billiards3D.Section
