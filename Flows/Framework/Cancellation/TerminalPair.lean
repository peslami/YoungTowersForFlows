module

public import Flows.Framework.Cancellation.PairGap

/-! # Initial inverse returns and the terminal pair estimate -/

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

variable {q : Measure ((X × X) × (ℕ → ι))} [IsFiniteMeasure q]

/-- Mass of continuing pairs.
The initial inverse returns preserve mass. Each subsequent
replacement has mass at most one at every pair. -/
theorem pairEvolution_mass (h : Boxes.Geometry T.ν V.E.m.snd Z weights D α r B)
    (start k : ℕ) : V.pairEvolution h q start k univ ≤ q univ := by
  induction k with
  | zero => simp [pairEvolution]
  | succ k ih =>
    let _ := V.pairEvolution_finite h q start k
    rw [pairEvolution,Measure.map_apply (measurable_pairBack T) MeasurableSet.univ,preimage_univ]
    split
    · exact ih
    rw [Measure.map_apply measurable_replacedPair MeasurableSet.univ,preimage_univ,
      Measure.compProd_apply MeasurableSet.univ]
    refine le_trans ?_ ih
    rw [← lintegral_one]
    exact lintegral_mono fun p => by
      rw [preimage_univ]
      exact V.pairChoice_mass h p

/-- Initial block of returns.
Before common replacements begin, the pair measure is the
image under the corresponding iterate of the inverse return. -/
theorem pairEvolution_before (h : Boxes.Geometry T.ν V.E.m.snd Z weights D α r B)
    (q : Measure ((X × X) × (ℕ → ι))) {start k : ℕ} (hk : k ≤ start) :
    V.pairEvolution h q start k = q.map (pairBack T)^[k] := by
  induction k with
  | zero => simp [pairEvolution]
  | succ k ih =>
    rw [pairEvolution,ite_eq_left (show k < start from hk),ih (by omega),
      Measure.map_map (measurable_pairBack T) ((measurable_pairBack T).iterate k),
      Function.iterate_succ']

/-- Endpoint after the initial block.
The two futures follow the same sequence of inverse branches. -/
theorem endpoint_iterate (T : YoungStructure ψ X Y ι) (j : Bool)
    (p : (X × X) × (ℕ → ι)) (k : ℕ) :
    pairEndpoint j ((pairBack T)^[k] p) = (backward T.B)^[k] (pairEndpoint j p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    cases j <;> rfl

/-- Removing the common translation.
At a fixed initial pair both endpoint values undergo exactly
the same translation in height, which disappears on integration. -/
theorem gap_integral (U : X × (ℕ → ι) → ℝ → ℝ) (p : (X × X) × (ℕ → ι)) (k : ℕ) :
    (∫ s, pairGap (V.transported U k) p s ^ 2) =
      ∫ s, pairGap U ((pairBack T)^[k] p) s ^ 2 := by
  rw [← integral_add_right_eq_self (fun s => pairGap U ((pairBack T)^[k] p) s ^ 2)
    (elapsed tail V.previousTime k p.2)]
  simp only [pairGap,transported,endpoint_iterate]
  rfl

omit [MetricSpace X] in
/-- Integrable paired square.
Uniform height bounds give integrability for every finite
measure on pairs with a common past. -/
theorem gap_square (hm : Measurable (uncurry U)) (hb : ∀ p, HeightBound (U p) K)
    (hk : 0 ≤ K) :
    Integrable (fun z => uncurry (pairGap U) z ^ 2) (q.prod volume) := by
  have hf : Measurable (uncurry (pairGap U)) := measurable_pairGap hm measurable_id
  have hs (p) : Measurable (U p) := hm.comp (measurable_const.prodMk measurable_id)
  exact (HeightBound.product hf (fun p =>
    (hb (pairEndpoint false p)).difference (hb (pairEndpoint true p)) (hs _) (hs _))
    (by positivity)).1

/-- Initial transport in the product norm.
Move the first block of returns from the profiles to the
measure of pairs before estimating the remaining comparisons. -/
theorem initial_gap_norm (h : Boxes.Geometry T.ν V.E.m.snd Z weights D α r B)
    (hm : Measurable (uncurry U)) (hb : ∀ p, HeightBound (U p) K) (hk : 0 ≤ K)
    (start : ℕ) :
    productHeight q (pairGap (V.transported U start)) =
      productHeight (V.pairEvolution h q start start) (pairGap U) := by
  have ht (p) : HeightBound (V.transported U start p) K := by
    apply (hb ((backward T.B)^[start] p)).translated
      (a := -elapsed tail V.previousTime start p.2)
    exact Eventually.of_forall fun s => by simp [transported]
  have hi := gap_square (q := q) (V.measurable_transport hm start) ht hk
  have hj := gap_square (q := q.map (pairBack T)^[start]) hm hb hk
  rw [V.pairEvolution_before h q le_rfl,productHeight,productHeight,
    integral_prod _ hi,integral_prod _ hj,
    integral_map ((measurable_pairBack T).iterate start).aemeasurable
      hj.integral_prod_left.aestronglyMeasurable]
  exact congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun p =>
    V.gap_integral U p start))

/-- Terminal contribution.
For sufficiently small scales the initial variation estimate
bounds the final difference on every continuing pair. The
threshold is uniform over the box family and both depths. -/
theorem terminal_gap (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (hb : β ≤ 1/4) (he : 0 ≤ η) (he' : η ≤ 1) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ {B : Boxes.Data X (ℕ → ι)} {D α r : ℝ}
      (h : Boxes.Geometry T.ν V.E.m.snd Z weights D α r B)
      {v : X → ℝ → ℝ}, EntryEstimates T v γ C a →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ t : ℝ, a ^ (1+β/2) ≤ t → ∀ start k : ℕ,
      ∀ q : Measure ((X × X) × (ℕ → ι)), ∀ [IsFiniteMeasure q],
      let n := ⌈A * Real.log (1/a)⌉₊
      productHeight (V.pairEvolution h q start k)
        (pairGap (V.entryDifference B v n 0 η t)) ≤ Real.sqrt (q.real univ) * a^2 := by
  let emptyBoxes : Boxes.Data X (ℕ → ι) := ⟨∅,fun _ _ _ => 0,∅⟩
  filter_upwards [V.initial_square (B := emptyBoxes) hc hg hz hb he he',
    self_mem_nhdsWithin] with a ha hs
  intro B D α r h v hv A hA t ht start k q _ n
  have hpos : 0 < a := hs
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  let _ := V.pairEvolution_finite h q start k
  have hm : Measurable (uncurry (pairGap (V.entryDifference B v n 0 η t))) :=
    measurable_pairGap (V.entryDifference_bounds h hv n 0 η hp).1 measurable_id
  have hu (z : (X × X) × (ℕ → ι)) :
      HeightBound (pairGap (V.entryDifference B v n 0 η t) z) (a^2) :=
    ha hv A hA t ht z.1.1 z.1.2 z.2
  apply (HeightBound.product hm hu (sq_nonneg a)).2.trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (ENNReal.toReal_mono (measure_ne_top q univ) (V.pairEvolution_mass h start k))) (sq_nonneg _)

end
end Flows.Framework.YoungStructure.Realization
