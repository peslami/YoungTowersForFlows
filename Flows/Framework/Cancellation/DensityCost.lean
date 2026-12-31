module

public import Flows.Framework.Cancellation.HeightMass

/-! # Integrated cost of the two density remainders -/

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
variable {q : Measure ((X × X) × (ℕ → ι))} {G : Boxes.Data X Y} {b : ℝ}

/-- Translation through a replacement and a return.
Subtract the old shift and add the shift at the replacement
point together with its preceding return time. -/
def returnShift (x : X) (y v : ℕ → ι) :=
  T.B.shift x (V.π v) - T.B.shift x (V.π y) + V.previousTime v

/-- Measurability of the translation.
Both shifts use the same future. -/
theorem measurable_returnShift : Measurable (fun p : (X × (ℕ → ι)) × (ℕ → ι) =>
    V.returnShift p.1.1 p.1.2 p.2) :=
  ((T.shift.comp ((measurable_fst.comp measurable_fst).prodMk (V.measurable.comp measurable_snd))).sub
    (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst))))).add
        (V.measurable_previousTime.comp measurable_snd)

/-- Remainder profile.
Keep the translation of the specified endpoint. -/
def lossMean (B : Boxes.Data X (ℕ → ι)) (j : Bool) (U : X × (ℕ → ι) → ℝ → ℝ)
    (p : (X × X) × (ℕ → ι)) (s : ℝ) :=
  ∫ v, U (backward T.B ((pairEndpoint j p).1,v))
    (s + V.returnShift (pairEndpoint j p).1 p.2 v) ∂V.pairLoss B j p

/-- Mass of each remainder.
On continuing pairs compare with the full replacement.
At separation the remainder is zero. -/
theorem pairLoss_mass (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (j : Bool) (p : (X × X) × (ℕ → ι)) : V.pairLoss B j p univ ≤ 1 := by
  classical
  by_cases hp : p ∈ separatedPairs B
  · rw [pairLoss,dite_eq_right hp.1]
    simp
  have he := V.replacePast_mass h (pairEndpoint j p)
  rw [← V.pairLoss_add h j hp,Measure.map_apply (f := Prod.mk (pairEndpoint j p).1)
    (measurable_const.prodMk measurable_id) MeasurableSet.univ,preimage_univ,
    add_apply] at he
  exact le_trans le_add_self he

/-- Measurability of the remainder profile.
Keep height as a parameter of the finite kernel integral. -/
theorem measurable_lossMean (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (j : Bool) (hu : Measurable (uncurry U)) :
    Measurable (uncurry (V.lossMean B j U)) := by
  let _ := T.symbols
  let _ := T.countable
  let κ : Kernel ((X × X) × (ℕ → ι)) (ℕ → ι) :=
    ⟨V.pairLoss B j,V.measurable_pairLoss h j⟩
  let _ : IsFiniteKernel κ := ⟨1,ENNReal.one_lt_top,V.pairLoss_mass h j⟩
  let f := fun z : (((X × X) × (ℕ → ι)) × ℝ) × (ℕ → ι) =>
    U (backward T.B ((pairEndpoint j z.1.1).1,z.2))
      (z.1.2 + V.returnShift (pairEndpoint j z.1.1).1 z.1.1.2 z.2)
  have hm : Measurable f := by
    have hx := (measurable_pairEndpoint (X := X) (ι := ι) j).fst
    exact hu.comp (((measurable_backward T.strips.inverse).comp
      ((hx.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).add (V.measurable_returnShift.comp
          (((hx.prodMk measurable_snd).comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd))))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap (Prod.fst (β := ℝ)) measurable_fst)).measurable

/-- Squared cost for one pair.
Reinsert the fixed future and apply the height estimate
to the dominated measure of the remainder. -/
theorem lossMean_square (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (j : Bool) (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K)
    (hk : 0 ≤ K) (ha : 0 ≤ a) (p : (X × X) × (ℕ → ι))
    (hp : (V.pairLoss B j p).map (Prod.mk (pairEndpoint j p).1) ≤
      ENNReal.ofReal a • V.replacePast B (pairEndpoint j p)) :
    heightMass (V.lossMean B j U p) ≤ ENNReal.ofReal (a^2) *
      ∫⁻ z, heightMass (U (backward T.B z)) ∂V.replacePast B (pairEndpoint j p) := by
  let _ := T.symbols
  let _ := T.countable
  let x := (pairEndpoint j p).1
  let τ := fun z : X × (ℕ → ι) => V.returnShift x p.2 z.2
  have ht : Measurable τ :=
    V.measurable_returnShift.comp ((measurable_const.prodMk measurable_const).prodMk measurable_snd)
  have hm := V.replacePast_mass h (pairEndpoint j p)
  let _ : IsFiniteMeasure (V.replacePast B (pairEndpoint j p)) :=
    ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have hg := measurable_backward T.strips.inverse
  have hx : Measurable (Prod.mk x : (ℕ → ι) → X × (ℕ → ι)) :=
    measurable_const.prodMk measurable_id
  have he := heightMass_mean (U := U ∘ backward T.B) hm ha hp
    (hu.comp ((hg.comp measurable_fst).prodMk measurable_snd)) (fun z => hb _) hk ht
  have hw (s : ℝ) : (∫ z, U (backward T.B z) (s + τ z) ∂(V.pairLoss B j p).map (Prod.mk x)) =
      V.lossMean B j U p s :=
    integral_map hx.aemeasurable
      (hu.comp (hg.prodMk (measurable_const.add ht))).aestronglyMeasurable
  simp only [comp_apply] at he
  exact (congrArg heightMass (funext hw)).symm.le.trans he

/-- Density cost at depth k.
Test the squared cost directly on reachable pairs. This
uses only measurable profiles and endpoint domination. -/
theorem density_cost :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      {D α r b β R L K : ℝ} (_h : Geometry T.ν V.stableMeasure Z weights D α r G)
      (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
      (k : ℕ) (j : Bool) {q : Measure ((X × X) × (ℕ → ι))},
      FullTests q (V.ReachablePair G D b β r R k) → 0 ≤ L →
      q.map (pairEndpoint j) ≤ ENNReal.ofReal L •
        V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) →
      ∀ {U : X × (ℕ → ι) → ℝ → ℝ}, Measurable (uncurry U) →
      (∀ z, HeightBound (U z) K) → 0 ≤ K →
      let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
      let F := V.lossMean (V.symbolicBoxes G) j U
      Integrable (fun p => uncurry F p ^ 2) (q.prod volume) ∧
      productHeight q F ≤ J * (T.lam ^ T.ζ)^k *
        Real.sqrt (L * Real.exp (H.C * ε.val)) * productHeight m U := by
  obtain ⟨J,hJ,hdec⟩ := V.pairLoss_decay
  refine ⟨J,hJ,?_⟩
  intro G Z weights D α r b β R L K h H ε k j q hq hl hn U hu hb hk m F
  let _ := T.symbols
  let _ := T.countable
  let _ : IsFiniteMeasure m := (V.weightedBase_visit H ⟨ε,rfl⟩).1
  have hg := V.symbolic_geometry h
  have he := (V.visit_endpoints hg H ε (measurable_pairEndpoint j) hn).2
  rw [← ENNReal.ofReal_mul hl] at he
  have hm := (V.measurable_replacePast hg).comp (measurable_pairEndpoint j)
  have hf := V.measurable_lossMean hg j hu
  have ht := T.distortion.factor
  have hw := measurable_backward T.strips.inverse
  refine heightMass_bind hm hw (by positivity) (by positivity) he hu hb hk hf ?_
  refine hq {p | heightMass (F p) ≤ ENNReal.ofReal ((J * (T.lam ^ T.ζ)^k)^2) *
    ∫⁻ z, heightMass (U (backward T.B z)) ∂V.replacePast (V.symbolicBoxes G) (pairEndpoint j p)} ?_ ?_
  · exact measurableSet_le (measurable_heightMass hf)
      (measurable_const.mul ((Measure.measurable_lintegral
        ((measurable_heightMass hu).comp hw)).comp hm))
  rintro _ ⟨_,l,l',s,u,hs,_,rfl⟩
  exact V.lossMean_square hg j hu hb hk (by positivity) _
    (hdec hg k ((l k,l' k),s k) (hs.distance le_rfl) j)

/-- Density contribution to the width recurrence.
Use the retained initial measure and count the next inverse
return in the endpoint growth factor. -/
theorem density_width :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      {D α r b β R L C γ a η t : ℝ} (h : Geometry T.ν V.stableMeasure Z weights D α r G)
      (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
      (j : Bool) {q : Measure ((X × X) × (ℕ → ι))} [IsFiniteMeasure q],
      FullTests q (V.ReachablePair G D b β r R 0) → 0 ≤ L →
      q.map (pairEndpoint j) ≤ ENNReal.ofReal L •
        V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C a → 0 ≤ C → 0 < a →
      0 ≤ η → η ≤ 1 → t ∈ Ioc (0 : ℝ) 1 → ∀ start k n i : ℕ,
      let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
      let B := V.symbolicBoxes G
      let F := V.lossMean B j (V.entryDifference B v n i η t)
      let q' := V.pairEvolution (V.symbolic_geometry h) q start k
      Integrable (fun p => uncurry F p ^ 2) (q'.prod volume) ∧
      productHeight q' F ≤ J * (T.lam ^ T.ζ)^k *
        Real.sqrt (L * Real.exp (H.C * ε.val * (k+1))) * V.entryWidth m B v n i η := by
  obtain ⟨J,hJ,hh⟩ := V.density_cost
  refine ⟨J,hJ,?_⟩
  intro G Z weights D α r b β R L C γ a η t h H ε j q hfin hq hl hn v hv hc ha he he' ht
    start k n i m B F q'
  let _ : IsFiniteMeasure m := (V.weightedBase_visit H ⟨ε,rfl⟩).1
  have hg := V.symbolic_geometry h
  have hp := V.pairEvolution_le hg H ε j hn start k
  rw [← ENNReal.ofReal_mul hl] at hp
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds hg hv n i η ht.1
  have ht' := ht.1
  obtain ⟨hi,hb'⟩ := hh h H ε k j (reachable_evolution h hq start k)
    (by positivity) hp hm hb (by positivity)
  have hw := ((V.entryWidth_bounds (m := m) hg hv hc ha he he' n i).2 t ht).2
  have hlam := T.distortion.factor
  rw [mul_add,mul_one,Real.exp_add,← mul_assoc L]
  exact ⟨hi,hb'.trans (mul_le_mul_of_nonneg_left hw (by positivity))⟩

end
end Flows.Framework.YoungStructure.Realization
