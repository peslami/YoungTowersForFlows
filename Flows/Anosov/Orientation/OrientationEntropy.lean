module

public import Flows.Anosov.Orientation.OrientationItinerary

/-! # Equality of entropy across the double cover -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double.Lifts
open Flow
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N]
    {A : Flow M} {B : Flow N} {p : Double M N}
variable {μ : Measure M} {ν : Measure N}

omit [MetricSpace M] [MetricSpace N] [MeasurableSpace M] [ChartedSpace Space M]
  [ChartedSpace Space N] [BorelSpace M] [BorelSpace N] in
/-- Entropy of two labels.
Apply the logarithmic inequality at mass one half. -/
theorem binary [IsFiniteMeasure ν] (hν : ν univ = 1) {f : N → Bool} (hf : Measurable f) :
    Cells.H ν f ≤ log 2 := by
  have hh (x : ℝ) (hx : 0 ≤ x) : -x * log x ≤ x * log 2 + (1/2 - x) := by
    rcases hx.eq_or_lt with h|h
    · subst x; norm_num
    have he := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show 0 < 1/2/x by positivity)) h.le
    rw [log_div (by norm_num) h.ne',log_div one_ne_zero (by norm_num),log_one,
      sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at he
    linarith
  have ht : ∑ i, Cells.mass ν f i = 1 :=
    (Cells.total hf).trans (by simp [measureReal_def,hν])
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hh (Cells.mass ν f i) measureReal_nonneg)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,ht,Finset.sum_const]
  norm_num

/-- Bounded cost of the first sheet.
Refine the projected code by the initial sheet and apply the decoding result. -/
theorem overhead (h : p.Lifts A B) (hp : MeasurePreserving p.proj ν μ)
    [IsFiniteMeasure ν] (hν : ν univ = 1) (s : p.Section) (q : Partition N) (n : ℕ) :
    B.refinedEntropy ν q n ≤ A.refinedEntropy μ (s.code B q) n + log 2 := by
  let := B.compact
  have hf := (A.measurable_word (s.code B q) n).comp hp.measurable
  rw [word_entropy,word_entropy,← Cells.pull hp (A.measurable_word (s.code B q) n)]
  refine le_trans ?_ ((Cells.pair hν hf s.measurable_mark).trans
    (add_le_add le_rfl (binary hν s.measurable_mark)))
  apply Cells.mono (B.measurable_word q n) (hf.prodMk s.measurable_mark)
  exact fun x y he => h.decode s q n x y (congrArg Prod.snd he) (congrArg Prod.fst he)

omit [BorelSpace N] in
/-- Projection of an invariant measure.
Transport the time-one invariance through the projection. -/
theorem projected (h : p.Lifts A B) (hp : MeasurePreserving p.proj ν μ)
    {t : ℝ} (hi : MeasurePreserving (B.act t) ν ν) :
    MeasurePreserving (A.act t) μ μ := by
  have hm := (A.spatial t).continuous.measurable
  refine ⟨hm,?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,
    show A.act t ∘ p.proj = p.proj ∘ B.act t from (funext (h t)).symm,
    ← Measure.map_map hp.measurable hi.measurable,hi.map_eq]

/-- Equality of time-one entropy.
Compare the two refinement rates using the sheet bound in one direction and pullback in the other. -/
theorem entropy (h : p.Lifts A B) (hp : MeasurePreserving p.proj ν μ)
    (hν : ν univ = 1) (hi : MeasurePreserving (B.act 1) ν ν) :
    B.entropy ν = A.entropy μ := by
  let := A.compact
  let := B.compact
  have hμ : μ univ = 1 := by
    rw [← hp.map_eq,Measure.map_apply hp.measurable MeasurableSet.univ,preimage_univ,hν]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  apply le_antisymm
  · obtain ⟨s⟩ := p.has_section
    exact Flow.entropy_le hμ (h.projected hp hi) fun q =>
      ⟨s.code B q,_,h.overhead hp hν s q⟩
  apply Flow.entropy_le hν hi
  intro q
  let r : Partition N := ⟨q.k,q.code ∘ p.proj,q.measurable.comp hp.measurable⟩
  refine ⟨r,0,fun n => ?_⟩
  have he : B.word r n = A.word q n ∘ p.proj := by
    funext x i
    exact congrArg q.code (h.iterate i.val x)
  rw [word_entropy,word_entropy,he,Cells.pull hp (A.measurable_word q n),add_zero]

end Flows.Anosov.Double.Lifts
