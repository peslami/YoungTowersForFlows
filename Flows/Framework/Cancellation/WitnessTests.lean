module

public import Flows.Framework.Cancellation.WitnessSquare

/-! # Geometric tests for the two-past measure -/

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

/-- Successive tests on two pasts.
For a fixed original future integrate the triple first,
then use the two restricted past measures in order. -/
theorem witnessSquare_ae [IsFiniteMeasure (T.ν.withDensity w)]
    {Q : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) → Prop}
    (hm : MeasurableSet {z | Q z})
    (hq : ∀ P : G.boxes, ∀ᵐ x ∂T.ν.restrict (Z ∩ P.val.1), ∀ᵐ t ∂σ P x,
      ∀ᵐ y ∂V.E.m.snd.restrict (V.π ⁻¹' P.val.2),
        ∀ᵐ y' ∂V.E.m.snd.restrict (V.π ⁻¹' P.val.2), Q ((x,t),y,y')) :
    ∀ᵐ z ∂V.witnessSquare hg hZ h w, Q z := by
  let _ := hg.countable.to_subtype
  apply Measure.ae_sum_iff.mpr
  intro P
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  let S := V.π ⁻¹' P.val.2
  let m := V.E.m.snd.restrict S
  have hp := (hg.positive P.val P.property).2
  rw [stableMeasure,Measure.map_apply V.measurable (hg.measurable P.val P.property).2] at hp
  let _ := sectionSquare_finite hp
  let A := Z ∩ P.val.1
  have ha := hZ.inter (hg.measurable P.val P.property).1
  let κ := (h P).estimates.tripleKernel ha
  have ht : FullTests ((T.ν.withDensity w).restrict A)
      (fun x => ∀ᵐ t ∂κ x, ∀ᵐ y ∂m, ∀ᵐ y' ∂m, Q ((x,t),y,y')) := by
    intro U _ hu
    refine ((withDensity_absolutelyContinuous T.ν w).restrict A).ae_le ?_
    filter_upwards [hq P,(h P).estimates.tripleKernel_eq ha] with x hx heq
    apply hu
    unfold κ
    rw [heq]
    exact hx
  have hj := ht.compProd (κ := κ) (R := fun z => ∀ᵐ y ∂m, ∀ᵐ y' ∂m, Q (z,y,y')) (fun _ hx => hx)
  rw [← Measure.compProd_const]
  refine hj.compProd (κ := Kernel.const _ (sectionSquare V.E.m.snd S)) (R := Q)
    ?_ _ hm (fun _ hx => hx)
  intro z hz
  rw [Kernel.const_apply,sectionSquare,pastMeasure,Measure.prod_smul_left,Measure.prod_smul_right]
  apply Measure.smul_absolutelyContinuous.ae_le
  apply Measure.smul_absolutelyContinuous.ae_le
  apply Measure.smul_absolutelyContinuous.ae_le
  exact (Measure.ae_prod_iff_ae_ae
    (hm.preimage (measurable_const (a := z) |>.prodMk measurable_id))).mpr hz

/-- Witness displacement.
Use the two futures of the triple and the two symbolic
pasts in the same order as the rectangle identity. -/
def witnessOffset (z : (X × Triple X) × ((ℕ → ι) × (ℕ → ι))) :=
  displacement T.B.shift z.1.2.1 z.1.2.2.1 (V.π z.2.1) (V.π z.2.2)

/-- Measurability of the witness displacement.
Each corner is obtained from a future and a projected past. -/
theorem measurable_witnessOffset : Measurable V.witnessOffset := by
  have hf (x : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) → X)
      (y : (X × Triple X) × ((ℕ → ι) × (ℕ → ι)) → (ℕ → ι))
      (hx : Measurable x) (hy : Measurable y) :
      Measurable (fun z => T.B.shift (x z) (V.π (y z))) :=
    T.shift.comp (hx.prodMk (V.measurable.comp hy))
  unfold witnessOffset displacement
  refine (((hf _ _ ?_ ?_).sub (hf _ _ ?_ ?_)).sub (hf _ _ ?_ ?_)).add (hf _ _ ?_ ?_)
  all_goals fun_prop

/-- Shared section of a witness.
All three futures and both pasts belong to the respective
factors of a single box. -/
def squareInside (B : Boxes.Data X (ℕ → ι)) :
    Set ((X × Triple X) × ((ℕ → ι) × (ℕ → ι))) :=
  {z | ∃ P ∈ B.boxes, z.1.1 ∈ P.1 ∧ z.1.2.1 ∈ P.1 ∧ z.1.2.2.1 ∈ P.1 ∧
    z.2.1 ∈ P.2 ∧ z.2.2 ∈ P.2}

omit [MetricSpace X] in
/-- Measurability of the shared section test.
Take the countable union of the rectangular tests. -/
theorem measurable_squareInside (hB : Geometry ν μ Z weights D α r B) :
    MeasurableSet (squareInside B) := by
  have he : squareInside B = ⋃ P ∈ B.boxes,
      (P.1 ×ˢ (P.1 ×ˢ (P.1 ×ˢ (univ : Set (Ici (1:ℝ)))))) ×ˢ (P.2 ×ˢ P.2) := by
    ext z
    simp only [squareInside,mem_ofPred_eq,mem_iUnion,exists_prop,mem_prod,mem_univ,and_true,and_assoc]
  rw [he]
  refine MeasurableSet.biUnion hB.countable fun P hp => ?_
  obtain ⟨hx,hy⟩ := hB.measurable P hp
  exact (hx.prod (hx.prod (hx.prod MeasurableSet.univ))).prod (hy.prod hy)

/-- Support in a shared box.
Use the support hypothesis at fixed original future and
the restricted measure for each past. -/
theorem witnessSquare_inside [IsFiniteMeasure (T.ν.withDensity w)] :
    ∀ᵐ z ∂V.witnessSquare hg hZ h w, z ∈ squareInside (V.symbolicBoxes G) := by
  apply V.witnessSquare_ae hg hZ h (measurable_squareInside (V.symbolic_geometry hg))
  intro P
  obtain ⟨hx,hy⟩ := hg.measurable P.val P.property
  filter_upwards [ae_restrict_mem (hZ.inter hx),(h P).support] with x hx' ht
  filter_upwards [ht] with t ht'
  filter_upwards [ae_restrict_mem (hy.preimage V.measurable)] with y hy'
  filter_upwards [ae_restrict_mem (hy.preimage V.measurable)] with u hu
  exact ⟨(P.val.1,V.π ⁻¹' P.val.2),⟨P.val,P.property,rfl⟩,hx'.2,ht'.1,ht'.2,hy',hu⟩

/-- Upper bound for the rectangle displacement.
For the two prescribed futures apply the gauge comparison
at the first past, followed by the bound at the second past. -/
theorem witnessOffset_le [IsFiniteMeasure (T.ν.withDensity w)] (hc : 0 ≤ C) (hr : 0 ≤ ρ) :
    ∀ᵐ z ∂V.witnessSquare hg hZ h w, |V.witnessOffset z| ≤ C*(C*ρ) := by
  apply V.witnessSquare_ae hg hZ h
    (measurableSet_le (continuous_abs.measurable.comp V.measurable_witnessOffset) measurable_const)
  intro P
  have hm := (hg.measurable P.val P.property).2
  have hp : MeasurePreserving V.π V.E.m.snd V.stableMeasure := ⟨V.measurable,rfl⟩
  filter_upwards [(h P).support,(h P).size,(h P).follows] with x hs ht hf
  filter_upwards [hs,ht,hf] with t hs' ht' hf'
  have hu := (hf'.2 []).bound P.val P.property hs'.1 hs'.2
  filter_upwards [ae_restrict_mem (hm.preimage V.measurable),
    ae_restrict_of_ae (hp.quasiMeasurePreserving.ae ((ae_restrict_iff' hm).mp ht')),
    ae_restrict_of_ae (hp.quasiMeasurePreserving.ae hu)] with y hy hg' hy'
  filter_upwards [ae_restrict_mem (hm.preimage V.measurable),
    ae_restrict_of_ae (hp.quasiMeasurePreserving.ae (hy' hy))] with u hu' hu''
  have he := (hu'' hu').trans (mul_le_mul_right (hg' hy).2 _)
  rw [← ENNReal.ofReal_mul hc] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end
end Flows.Framework.YoungStructure.Realization
