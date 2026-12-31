module

public import Flows.Framework.Cancellation.GapTriangle

/-! # Norm recurrence along paired returns -/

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
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

/-- Uniform bound on a remainder profile.
Use the mass bound by one for square integrability. The
sharper density estimate supplies the decay separately. -/
theorem lossMean_height (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K)
    (j : Bool) (p : (X × X) × (ℕ → ι)) : HeightBound (V.lossMean B j U p) K := by
  let _ := T.symbols
  let _ := T.countable
  let m := V.pairLoss B j p
  have hn : m univ ≤ 1 := V.pairLoss_mass h j p
  let _ : IsFiniteMeasure m := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  let z := pairEndpoint j p
  have ht : Measurable (V.returnShift z.1 z.2) :=
    V.measurable_returnShift.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (uncurry (V.returnedValue U z)) :=
    hu.comp (((measurable_backward T.strips.inverse).comp
      (measurable_const.prodMk measurable_fst)).prodMk (measurable_snd.add (ht.comp measurable_fst)))
  have hw (y) : HeightBound (V.returnedValue U z y) K :=
    (hb (backward T.B (z.1,y))).translated (a := -V.returnShift z.1 z.2 y)
      (Eventually.of_forall fun s => by simp [returnedValue])
  obtain ⟨hi,he⟩ := HeightBound.product (m := m) hm hw hk
  obtain ⟨hj,hg⟩ := dominated_height_square hn (μ := m) (a := 1) zero_le_one (by simp) hm hi
  rw [one_pow,one_mul] at hg
  have hx : m.real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hn
  have hy := he.trans (mul_le_of_le_one_left hk (Real.sqrt_le_one.mpr hx))
  exact ⟨hk,hj,hg.trans (Real.sqrt_le_iff.mp hy).2⟩

/-- Common term at the next depth.
Map the joint measure to the new pair. The coefficient of
the next gap is one, independently of the depth. -/
theorem common_next [IsFiniteMeasure q]
    (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hu : Measurable (uncurry U)) (hb : ∀ z, HeightBound (U z) K) (hk : 0 ≤ K)
    {start : ℕ} (hs : start ≤ k) :
    let F := V.commonMean B (nextGap T U)
    let m := V.pairEvolution h q start k
    Measurable (uncurry F) ∧ Integrable (fun z => uncurry F z ^ 2) (m.prod volume) ∧
      productHeight m F ≤ productHeight (V.pairEvolution h q start (k+1)) (pairGap U) := by
  intro F m
  let _ : IsFiniteMeasure m := V.pairEvolution_finite h q start k
  let g := pairBack T ∘ (replacedPair (X := X) (ι := ι))
  have hg : Measurable g := (measurable_pairBack T).comp measurable_replacedPair
  have hm : Measurable (uncurry (nextGap T U)) := measurable_pairGap hu hg
  have hx (z) : Measurable (U z) := hu.comp (measurable_const.prodMk measurable_id)
  have hw (z) : HeightBound (nextGap T U z) (2*K) :=
    (hb (pairEndpoint false (g z))).difference (hb (pairEndpoint true (g z))) (hx _) (hx _)
  obtain ⟨hi,he⟩ := V.commonMean_bound (q := m) h hm hw (by positivity)
  refine ⟨V.measurable_commonMean h hm,hi,he.trans ?_⟩
  have hh : V.pairEvolution h q start (k+1) = (m.compProd (V.pairKernel h)).map g := by
    rw [pairEvolution,ite_eq_right (not_lt.mpr hs),
      Measure.map_map (measurable_pairBack T) measurable_replacedPair]
  rw [hh]
  refine (heightMass_bound hm (L := productHeight ((m.compProd (V.pairKernel h)).map g)
    (pairGap U)) (Real.sqrt_nonneg _) ?_).2
  have hf : Measurable (uncurry (pairGap U)) := measurable_pairGap hu measurable_id
  rw [← heightMass_integral hf (gap_square hu hb hk),lintegral_map (measurable_heightMass hf) hg]
  exact le_rfl

/-- One return in the product norm.
Bound the old gap by its stopped part, the next gap,
the change of partner and the two density errors. -/
theorem gap_recurrence [IsFiniteMeasure q]
    (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n i : ℕ) (η : ℝ) (ht : 0 < t) {start : ℕ} (hs : start ≤ k) :
    let U := V.entryDifference B v n (i+1) η t
    let W := V.entryDifference B v n i η t
    let m := V.pairEvolution h q start k
    productHeight m (pairGap U) ≤
      productHeight (m.restrict (separatedPairs B)) (pairGap U) +
      (productHeight (V.pairEvolution h q start (k+1)) (pairGap W) +
      (Real.sqrt (∫ z, V.partnerEnergy W z ∂m.compProd (V.pairKernel h)) +
      (productHeight m (V.lossMean B false W) + productHeight m (V.lossMean B true W)))) := by
  intro U W m
  let _ : IsFiniteMeasure m := V.pairEvolution_finite h q start k
  obtain ⟨hu,hu'⟩ := V.entryDifference_bounds h hv n (i+1) η ht
  obtain ⟨hw,hw'⟩ := V.entryDifference_bounds h hv n i η ht
  obtain ⟨hg,hi,he⟩ := V.common_next (q := q) h hw hw' (by positivity) hs
  obtain ⟨hj,hp⟩ := V.partner_mean_bound (q := m) h hw hw' (by positivity)
  have hf : Measurable (uncurry (pairGap U)) := measurable_pairGap hu measurable_id
  have hm : Measurable (uncurry (V.partnerDelta W)) := by
    have hx := measurable_partnerPoint T
    exact (hw.comp ((hx.comp measurable_fst).prodMk measurable_snd)).sub
      (hw.comp ((hx.comp measurable_fst).prodMk
        (measurable_snd.add (V.measurable_partnerOffset.comp measurable_fst))))
  have hl := V.measurable_lossMean h false hw
  have hk := (HeightBound.product (m := m) hl
    (V.lossMean_height h hw hw' (by positivity) false) (by positivity)).1
  refine (productHeight_step (measurable_separated h) hf hg (V.measurable_commonMean h hm)
    hl (V.measurable_lossMean h true hw) (gap_square hu hu' (by positivity)) hi hj hk
    (V.gap_step h hv hc ha n i η ht)).trans ?_
  exact add_le_add le_rfl (add_le_add he (add_le_add hp le_rfl))

/-- Summation over remaining returns.
Extend the nonnegative stopping sum to the whole range,
but start the other errors only after the initial block. -/
theorem sum_gap_steps {F S E : ℕ → ℝ} {start i : ℕ} (hs : start ≤ i)
    (hn : ∀ k, 0 ≤ S k)
    (h : ∀ k, start ≤ k → k < i → F k ≤ S k + (F (k+1) + E k)) :
    F start ≤ F i + (∑ k ∈ Finset.range i, S k) + ∑ k ∈ Finset.Ico start i, E k := by
  suffices ∀ j, start ≤ j → j ≤ i →
      F start ≤ F j + (∑ k ∈ Finset.range j, S k) + ∑ k ∈ Finset.Ico start j, E k from
    this i hs le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simpa using (Finset.sum_nonneg (s := Finset.range start) (f := S) fun k _ => hn k)
  | succ j hj ih =>
    intro hji
    rw [Finset.sum_range_succ,Finset.sum_Ico_succ_top hj]
    linarith [ih (by omega),h j hj hji]

/-- Combined error of a common replacement.
Take the change of partner together with the two remainders,
each measured before the common return. -/
def replacementCost (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (q : Measure ((X × X) × (ℕ → ι))) (U : X × (ℕ → ι) → ℝ → ℝ) :=
  Real.sqrt (∫ z, V.partnerEnergy U z ∂q.compProd (V.pairKernel h)) +
    (productHeight q (V.lossMean B false U) + productHeight q (V.lossMean B true U))

/-- Iteration from the initial block.
Move the first returns to the pair measure and telescope.
The terminal gap has index zero even when the initial
block exhausts all returns. -/
theorem iterated_gap [IsFiniteMeasure q]
    (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n : ℕ) (η : ℝ) (ht : 0 < t) {start i : ℕ} (hs : start ≤ i) :
    let W := fun j => V.entryDifference B v n j η t
    let m := V.pairEvolution h q start
    productHeight q (pairGap (V.transported (W (i-start)) start)) ≤
      productHeight (m i) (pairGap (W 0)) +
      (∑ k ∈ Finset.range i, productHeight ((m k).restrict (separatedPairs B))
        (pairGap (W (i-k)))) +
      ∑ k ∈ Finset.Ico start i, V.replacementCost h (m k) (W (i-k-1)) := by
  intro W m
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n (i-start) η ht
  rw [V.initial_gap_norm h hm hb (by positivity)]
  let F := fun k => productHeight (m k) (pairGap (W (i-k)))
  have he : productHeight (m i) (pairGap (W 0)) = F i := by simp [F]
  rw [he]
  refine sum_gap_steps (F := F) hs (fun _ => Real.sqrt_nonneg _) ?_
  intro k hk hki
  have hw := V.gap_recurrence (q := q) h hv hc ha n (i-k-1) η ht hk
  rw [show i-k-1+1 = i-k by omega] at hw
  unfold F
  rw [show i-(k+1) = i-k-1 by omega]
  exact hw

end
end Flows.Framework.YoungStructure.Realization
