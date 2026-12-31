module

public import Flows.Anosov.Equilibrium.GibbsEntropy
public import Flows.Anosov.Sections.SectionArcBounds

/-! # Small Borel partitions for the upper Gibbs bound -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ : Measure M} {φ : M → ℝ} {P α K : ℝ}

omit [ChartedSpace Space M] in
/-- A partition of prescribed mesh.
Record membership in each member of a finite cover by small balls. -/
theorem small_partition [CompactSpace M] {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Partition M, ∀ x y, q.code x = q.code y → dist x y < δ := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M => ball x (δ/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hd)⟩)
  let f := fun (x : M) (i : s) => if x ∈ ball i.val (δ/2) then true else false
  have hm : Measurable f := Measurable.of_eval fun i =>
    Measurable.ite isOpen_ball.measurableSet measurable_const measurable_const
  let e := Fintype.equivFin (s → Bool)
  refine ⟨⟨_,e ∘ f,(measurable_of_finite _).comp hm⟩,?_⟩
  intro x y h
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hy : y ∈ ball z (δ/2) := by
    have hh := congrFun (e.injective h) ⟨z,hz⟩
    simpa [f,mem_ball.mp hx] using hh
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  linarith only [dist_triangle_right x y z,hx',hy']

omit [MeasurableSpace M] [BorelSpace M] in
/-- Integer time.
Read each iterate of the time-one map as a flow translation. -/
theorem iterate_time_one (A : Flow M) (n : ℕ) (x : M) :
    (A.act 1)^[n] x = A.act n x := by
  induction n with
  | zero => simp [A.zero]
  | succ n ih => rw [Function.iterate_succ_apply',ih,A.add,Nat.cast_succ,add_comm]

/-- Small diameter throughout the orbit segment.
The last symbol controls the remaining time up to and including the
final integer time. -/
theorem small_words (A : Flow M) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Partition M, ∀ n : ℕ, 0 < n → ∀ x y, A.word q n x = A.word q n y →
      ∀ t ∈ Icc (0 : ℝ) n, dist (A.act t x) (A.act t y) < δ := by
  let _ := A.compact
  obtain ⟨L,hL,h⟩ := Records.bounded_times A 1
  obtain ⟨q,hq⟩ := small_partition (M := M) (div_pos hd hL)
  refine ⟨q,?_⟩
  intro n hn x y hxy t ht
  obtain ⟨i,hi,ht'⟩ : ∃ i : ℕ, i < n ∧ t - (i:ℝ) ∈ Icc (0:ℝ) 1 := by
    rcases ht.2.eq_or_lt with he|he
    · refine ⟨n-1,by omega,?_⟩
      rw [he,Nat.cast_sub hn,Nat.cast_one]
      constructor <;> linarith
    refine ⟨⌊t⌋₊,(Nat.floor_lt ht.1).mpr he,sub_nonneg.mpr (Nat.floor_le ht.1),?_⟩
    linarith only [Nat.lt_floor_add_one t]
  have hh := hq _ _ (congrFun hxy ⟨i,hi⟩)
  simp only [iterate_time_one] at hh
  have he := h _ (show |t - (i:ℝ)| ≤ 1 by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    (A.act i x) (A.act i y)
  rw [A.add,A.add,sub_add_cancel] at he
  exact he.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp hh))

end Flows.Anosov.Flow
