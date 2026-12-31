module

public import Flows.Framework.Cancellation.TerminalPair

/-! # Cost of separation at an exceptional endpoint -/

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
variable {G : Boxes.Data X Y} {w : X → ℝ≥0∞} {q : Measure ((X × X) × (ℕ → ι))}

/-- Upper comparison for exceptional sets.
The upper density bound controls the weighted joint measure
of the inverse image of any geometric set. -/
theorem weighted_preimage :
    ∃ K : ℝ, 0 < K ∧ ∀ w : X → ℝ≥0∞, Measurable w → ∀ S : Set (X × Y),
      V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
        ENNReal.ofReal K * ((T.ν.withDensity w).prod V.stableMeasure) S := by
  obtain ⟨K,hK,h⟩ := V.E.bounds
  refine ⟨K,hK,fun w hw S => ?_⟩
  have hd : Measurable (fun p : X × (ℕ → ι) => w p.1) := hw.comp measurable_fst
  have hh : Measurable (fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2)) :=
    V.E.measurable.ennreal_ofReal
  have he : V.weightedBase w = ((T.ν.prod V.E.m.snd).withDensity
      (fun p => ENNReal.ofReal (V.E.H p.1 p.2))).withDensity (fun p => w p.1) :=
    congrArg (fun m => m.withDensity (fun p => w p.1)) V.E.joint
  have hm : V.weightedBase w ≤ ENNReal.ofReal K • (T.ν.withDensity w).prod V.E.m.snd := by
    rw [V.weighted_product hw,he,← withDensity_mul _ hh hd,← withDensity_smul _ hd]
    exact withDensity_mono (Eventually.of_forall fun p =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (h p.1 p.2).2) (w p.1))
  exact (hm _).trans (mul_le_mul_right (V.symbolic_preimage _ S) _)

/-- Separation set.
Neither a common replacement nor continuation unchanged
is available at these pairs. -/
def separatedPairs (B : Boxes.Data X (ℕ → ι)) : Set ((X × X) × (ℕ → ι)) :=
  {p | (¬ ∃ P ∈ B.boxes, p ∈ sameBox P) ∧ p ∉ bothOutside B}

omit [MetricSpace X] in
/-- Measurability of separation.
Use the countable family of shared boxes and the two
measurable endpoint projections. -/
theorem measurable_separated (h : Geometry ν μ Z weights D α r B) :
    MeasurableSet (separatedPairs B) := by
  have hc : MeasurableSet B.covered := MeasurableSet.biUnion h.countable fun P hp =>
    (h.measurable P hp).1.prod (h.measurable P hp).2
  have ho : MeasurableSet (bothOutside B) :=
    (hc.compl.preimage (measurable_pairEndpoint false)).inter
      (hc.compl.preimage (measurable_pairEndpoint true))
  have he : separatedPairs B = (⋃ P ∈ B.boxes, sameBox P)ᶜ ∩ (bothOutside B)ᶜ := by
    ext p
    simp [separatedPairs]
  rw [he]
  refine MeasurableSet.inter (MeasurableSet.biUnion h.countable ?_).compl ho.compl
  intro P hp
  obtain ⟨hx,hy⟩ := h.measurable P hp
  exact (hx.prod hx).prod hy

/-- Exceptional endpoint at separation.
Transfer the symbolic stopping test to the geometric boxes
at the projected past. -/
theorem separated_bad {b : ℝ} {p : (X × X) × (ℕ → ι)}
    (hp : V.PairReady G D b β r p.1.1 p.1.2 p.2)
    (hg : G.gauge p.1.1 p.1.2 (V.π p.2) ≤ ENNReal.ofReal (r^(1-2*β)))
    (hs : p ∈ separatedPairs (V.symbolicBoxes G)) :
    pairEndpoint false p ∈ (V.symbolicBoxes G).bad ∨
      pairEndpoint true p ∈ (V.symbolicBoxes G).bad := by
  rcases hp.now.separation hg with ⟨P,hP,hx,hz⟩|ho|he
  · exact (hs.1 ⟨(P.1,V.π ⁻¹' P.2),⟨P,hP,rfl⟩,⟨hx.1,hz.1⟩,hx.2⟩).elim
  · apply (hs.2 _).elim
    unfold bothOutside
    rw [V.symbolic_covered]
    exact ho
  exact he

/-- Mass at separation.
A measurable hull of the union preserves its outer measure. -/
theorem separated_mass (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    (hw : w ∈ weights) (hr : 0 < r) (hc : 0 ≤ D)
    (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hu : ∀ S : Set (X × Y), V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
        ENNReal.ofReal K * ((T.ν.withDensity w).prod V.stableMeasure) S)
    (hq : ∀ j, q.map (pairEndpoint j) ≤ ENNReal.ofReal L • V.weightedBase w)
    (hs : ∀ᵐ p ∂q, p ∈ separatedPairs (V.symbolicBoxes G) →
      p ∈ toMeasurable q (pairEndpoint false ⁻¹' (V.symbolicBoxes G).bad ∪
        pairEndpoint true ⁻¹' (V.symbolicBoxes G).bad)) :
    Real.sqrt (q.real (separatedPairs (V.symbolicBoxes G))) ≤
      Real.sqrt (2*L*K*D)*r^(α/2) := by
  let S := fun j => pairEndpoint j ⁻¹' (V.symbolicBoxes G).bad
  have hj (j : Bool) : q (S j) ≤ ENNReal.ofReal (L*(K*(D*r^α))) := by
    rw [ENNReal.ofReal_mul hl,ENNReal.ofReal_mul hk]
    refine (Measure.le_map_apply (measurable_pairEndpoint j).aemeasurable _).trans
      ((hq j _).trans ?_)
    exact mul_le_mul_right ((hu G.bad).trans (mul_le_mul_right (h.exceptional w hw) _)) _
  have hm : q (separatedPairs (V.symbolicBoxes G)) ≤
      ENNReal.ofReal (L*(K*(D*r^α)) + L*(K*(D*r^α))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_mono_ae (show separatedPairs (V.symbolicBoxes G) ≤ᵐ[q]
      toMeasurable q (S false ∪ S true) from hs)).trans ?_
    rw [measure_toMeasurable]
    exact (measure_union_le _ _).trans (add_le_add (hj _) (hj _))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity),mul_pow,Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hr.le]
  simp only [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

/-- Cost of one separation.
Apply the endpoint estimate at the current stage, before
the next common replacement. -/
theorem separated_cost [IsFiniteMeasure q]
    (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    (hw : w ∈ weights) (hr : 0 < r) (hd : 0 ≤ D)
    (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hu : ∀ S : Set (X × Y), V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
        ENNReal.ofReal K * ((T.ν.withDensity w).prod V.stableMeasure) S)
    (hq : ∀ j, q.map (pairEndpoint j) ≤ ENNReal.ofReal L • V.weightedBase w)
    (hs : ∀ᵐ p ∂q, p ∈ separatedPairs (V.symbolicBoxes G) →
      p ∈ toMeasurable q (pairEndpoint false ⁻¹' (V.symbolicBoxes G).bad ∪
        pairEndpoint true ⁻¹' (V.symbolicBoxes G).bad))
    (hv : EntryEstimates T v γ C r) (hc : 0 ≤ C)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (n i : ℕ) :
    productHeight (q.restrict (separatedPairs (V.symbolicBoxes G)))
      (pairGap (V.entryDifference (V.symbolicBoxes G) v n i η t)) ≤
        4*C*Real.sqrt (2*L*K*D)*r^(-η+α/2) := by
  have hh := V.transported_gap_cost (π₀ := q) (V.symbolic_geometry h) hv hc hr he he' ht
    n i 0 measurable_id (separatedPairs (V.symbolicBoxes G))
  have hz (U : X × (ℕ → ι) → ℝ → ℝ) : V.transported U 0 = U := by
    funext p s
    simp [transported,elapsed]
  simp only [hz,comp_id] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (V.separated_mass h hw hr hd hl hk hu hq hs)
    (by positivity : 0 ≤ 4*C*r^(-η))).trans_eq ?_)
  rw [Real.rpow_add hr]
  ring

end
end Flows.Framework.YoungStructure.Realization
