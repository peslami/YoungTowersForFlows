module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Covering measures with a lower threshold on elapsed time -/

@[expose] public section
open Set Filter MeasureTheory Real Function
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov

/-- Weighted covering family. Each index specifies a
set, a duration and the logarithm of its cost. -/
structure TimedCover (X I : Type) where
  ball : I → Set X
  time : I → ℝ
  logCost : I → ℝ

namespace TimedCover
variable {X Y I J : Type} (B : TimedCover X I)

/-- Admissible cover. Use countably many indices with
a common lower bound on their durations. -/
def Covers (Z : Set X) (T : ℝ) (E : Set I) : Prop :=
  E.Countable ∧ (∀ i ∈ E, T ≤ B.time i) ∧ Z ⊆ ⋃ i ∈ E, B.ball i

/-- Cost of a covering set. Use the exponential of its
logarithmic cost. -/
def cost (i : I) := ENNReal.ofReal (exp (B.logCost i))

/-- Limiting cost. Take the supremum over increasing
duration thresholds of the infimum of the total costs. -/
def value (Z : Set X) : ℝ≥0∞ :=
  ⨆ T : ℝ, ⨅ E : { E : Set I // B.Covers Z T E }, ∑' i : E.val, B.cost i.val

/-- Union of covers. The duration bound remains unchanged. -/
theorem covers_union {Z : ℕ → Set X} {T : ℝ} {E : ℕ → Set I}
    (h : ∀ n, B.Covers (Z n) T (E n)) :
    B.Covers (⋃ n, Z n) T (⋃ n, E n) := by
  refine ⟨countable_iUnion (fun n => (h n).1), ?_, ?_⟩
  · intro i hi
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi
    exact (h n).2.1 i hn
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp ((h n).2.2 hn)
  exact mem_iUnion₂.mpr ⟨p,mem_iUnion.mpr ⟨n,hp⟩,he⟩

/-- Outer measure. For countable subadditivity distribute
the available error over the entire family before choosing the covers. -/
def outer : OuterMeasure X where
  measureOf := B.value
  empty := by
    apply le_antisymm _ zero_le
    refine iSup_le fun T => ?_
    have he : B.Covers ∅ T ∅ := ⟨countable_empty,by simp,empty_subset _⟩
    exact iInf_le_of_le ⟨∅,he⟩ (by simp)
  mono := by
    intro X Y h
    refine iSup_mono (fun T => le_iInf fun E => ?_)
    obtain ⟨E,he,hw,hz⟩ := E
    exact iInf_le_of_le ⟨E,he,hw,h.trans hz⟩ le_rfl
  iUnion_nat := by
    intro Z _
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε (hb : (∑' n, B.value (Z n)) < ⊤)
    obtain ⟨u,hu,hl⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
    grw [← hl]
    rw [← tsum_add]
    refine iSup_le fun T => ?_
    have hh (n : ℕ) : ∃ E : Set I, B.Covers (Z n) T E ∧
        (∑' p : E, B.cost p.val) < B.value (Z n) + u n := by
      have hm : B.value (Z n) < B.value (Z n) + u n :=
        ENNReal.lt_add_right (ne_of_lt (by grw [← hb, ← le_tsum _])) (by simpa using (hu n).ne')
      unfold value at hm
      obtain ⟨E,hE⟩ := iInf_lt_iff.mp ((le_iSup _ T).trans_lt hm)
      exact ⟨E.val,E.property,hE⟩
    choose E he hc using hh
    refine iInf_le_of_le ⟨⋃ n, E n,B.covers_union he⟩ ?_
    exact (tsum_iUnion_le_tsum B.cost E).trans (tsum_le_tsum (fun n => (hc n).le))

/-- Change of cover. For each set meeting the source,
choose one target set containing its image. Charge repeated choices once. -/
theorem image_le (D : TimedCover Y J) (f : X → Y) (Z : Set X) (c : ℝ)
    (h : ∀ T : ℝ, ∃ L : ℝ, ∀ i, L ≤ B.time i → (B.ball i ∩ Z).Nonempty →
      ∃ j, T ≤ D.time j ∧ f '' (B.ball i ∩ Z) ⊆ D.ball j ∧ D.logCost j ≤ c + B.logCost i) :
    D.value (f '' Z) ≤ ENNReal.ofReal (exp c) * B.value Z := by
  let K := ENNReal.ofReal (exp c)
  have hk : K ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  refine iSup_le fun T => ?_
  obtain ⟨L,hL⟩ := h T
  unfold value
  refine le_trans ?_ (mul_le_mul_right (le_iSup _ L) K)
  rw [ENNReal.mul_iInf_of_ne hk ENNReal.ofReal_ne_top]
  refine le_iInf fun E => ?_
  obtain ⟨E,he,hw,hz⟩ := E
  let F := {i ∈ E | (B.ball i ∩ Z).Nonempty}
  have hf : F ⊆ E := fun _ hp => hp.1
  have hm (i : F) := hL i.val (hw _ i.property.1) i.property.2
  choose j hj hj' hj'' using hm
  have hc : D.Covers (f '' Z) T (range j) := by
    let _ := (he.mono hf).to_subtype
    refine ⟨countable_range j,forall_mem_range.mpr hj,?_⟩
    rintro _ ⟨z,hz',rfl⟩
    obtain ⟨p,hp,hz''⟩ := mem_iUnion₂.mp (hz hz')
    let i : F := ⟨p,hp,z,hz'',hz'⟩
    exact mem_iUnion₂.mpr ⟨j i,mem_range_self i,hj' i (mem_image_of_mem f ⟨hz'',hz'⟩)⟩
  refine iInf_le_of_le ⟨range j,hc⟩ ?_
  rw [← ENNReal.tsum_mul_left]
  have hs (k : range j) : ∃ i : F, j i = k.val := k.property
  choose u hu using hs
  have hi : Injective u := by
    intro k l heq
    exact Subtype.ext ((hu k).symm.trans (heq ▸ hu l))
  refine CompleteLattice.summable.tsum_le_tsum_of_inj (Set.inclusion hf ∘ u)
    ((Set.inclusion_injective hf).comp hi) (fun _ _ => zero_le) (fun k => ?_)
    CompleteLattice.summable
  change D.cost k.val ≤ ENNReal.ofReal (exp c) * B.cost (u k).val
  rw [← hu k, cost, cost, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hj'' (u k)))

end TimedCover
end Flows.Anosov
