module

public import Flows.Anosov.Conformal.AppendixCover

/-! # Borel measures from shrinking covers -/

@[expose] public section
open Set Filter MeasureTheory Real Function
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.TimedCover
variable {X I : Type} [MetricSpace X] {B : TimedCover X I}

/-- Shrinking family. The diameter tends to zero
uniformly as the lower duration threshold increases. -/
def Shrinks (B : TimedCover X I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ i, T ≤ B.time i →
    ∀ x ∈ B.ball i, ∀ y ∈ B.ball i, dist x y < ε

/-- Separated sets. A sufficiently long covering set can
meet at most one of two separated sets. -/
theorem Shrinks.separates (h : B.Shrinks) {U V : Set X} (hs : Metric.AreSeparated U V) :
    ∃ T : ℝ, ∀ i, T ≤ B.time i →
      (B.ball i ∩ U).Nonempty → (B.ball i ∩ V).Nonempty → False := by
  obtain ⟨s,hs,hd⟩ := hs
  obtain ⟨q,hq,hq'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (show 0 < s from pos_of_ne_zero hs)
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨T,hh⟩ := h q hp
  refine ⟨T,?_⟩
  rintro i hi ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
  have he := hq'.trans_le (hd y hy' z hz')
  rw [edist_dist,← ENNReal.ofReal_coe_nnreal] at he
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (hh i hi y hy z hz).le) he

/-- Metric outer measure. At a common large threshold
split the indices between the two separated sets. -/
theorem Shrinks.metric (h : B.Shrinks) : B.outer.IsMetric := by
  intro U V hs
  obtain ⟨T,hT⟩ := h.separates hs
  apply le_antisymm (measure_union_le _ _)
  change B.value U + B.value V ≤ B.value (U ∪ V)
  unfold value
  rw [ENNReal.iSup_add]
  refine iSup_le fun a => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun b => ?_
  let L := max T (max a b)
  refine le_iSup_of_le L (le_iInf fun E => ?_)
  obtain ⟨E,he,hW,hZ⟩ := E
  let F := fun S => {p ∈ E | (B.ball p ∩ S).Nonempty}
  have hc (S : Set X) (hS : S ⊆ U ∪ V) (k : ℝ) (hk : k ≤ L) :
      B.Covers S k (F S) := by
    refine ⟨he.mono (fun _ hp => hp.1),fun p hp => hk.trans (hW p hp.1),?_⟩
    intro z hz
    obtain ⟨p,hp,hp'⟩ := mem_iUnion₂.mp (hZ (hS hz))
    exact mem_iUnion₂.mpr ⟨p,⟨hp,z,hp',hz⟩,hp'⟩
  have hd : Disjoint (F U) (F V) := by
    refine Set.disjoint_left.mpr (fun p hp hp' => ?_)
    exact hT p ((le_max_left _ _).trans (hW p hp.1)) hp.2 hp'.2
  have hE : F U ∪ F V ⊆ E := union_subset (fun _ hp => hp.1) (fun _ hp => hp.1)
  refine le_trans (add_le_add
    (iInf_le _ ⟨F U,hc U subset_union_left a ((le_max_left _ _).trans (le_max_right _ _))⟩)
    (iInf_le _ ⟨F V,hc V subset_union_right b ((le_max_right _ _).trans (le_max_right _ _))⟩)) ?_
  change (∑' p : F U, B.cost p.val) + (∑' p : F V, B.cost p.val) ≤ ∑' p : E, B.cost p.val
  rw [← Summable.tsum_union_of_disjoint (f := B.cost) hd CompleteLattice.summable
    CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum_of_inj (Set.inclusion hE)
    (Set.inclusion_injective hE) (fun _ _ => zero_le) (fun _ => le_rfl)
    CompleteLattice.summable

variable [MeasurableSpace X] [BorelSpace X]

/-- Borel covering measure. Restrict the metric outer
measure to the Borel sets. -/
def measure (B : TimedCover X I) (h : B.Shrinks) : Measure X :=
  B.outer.toMeasure (by rw [BorelSpace.measurable_eq (α := X)]; exact h.metric.borel_le_caratheodory)

/-- Covering formula on Borel sets. The measure agrees
with the original infima and supremum. -/
theorem measure_apply (h : B.Shrinks) {Z : Set X} (hz : MeasurableSet Z) :
    B.measure h Z = B.value Z := toMeasure_apply _ _ hz

end Flows.Anosov.TimedCover
