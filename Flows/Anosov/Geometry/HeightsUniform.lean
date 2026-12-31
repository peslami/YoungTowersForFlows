module

public import Flows.Anosov.Geometry.HeightsHolder

/-! # Uniform estimates over a finite family of rectangles -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} (R : Heights A b)

/-- Extension to the closure.
Keep the same reference coordinates within the larger chart. -/
def extend (h : ∀ z ∈ closure R.I ×ˢ closure R.J, (z,(0:ℝ)) ∈ b.target) :
    Heights A b where
  adapted := R.adapted
  I := closure R.I
  J := closure R.J
  first := convex_iff_ordConnected.mp (convex_iff_ordConnected.mpr R.first).closure
  second := convex_iff_ordConnected.mp (convex_iff_ordConnected.mpr R.second).closure
  target := h
  a := R.a
  d := R.d
  h := R.h
  ha := subset_closure R.ha
  hd := subset_closure R.hd
  start := R.start

/-- Compact coordinate range.
Use the bounded coordinate ranges of the adapted chart. -/
theorem compact : IsCompact (closure R.I ×ˢ closure R.J) := by
  obtain ⟨a,d,t,_,_,_,he⟩ := R.adapted.1
  have hI : R.I ⊆ Icc (-a) a := by
    intro x hx
    have h := R.target (x,R.d) ⟨hx,R.hd⟩
    rw [he] at h
    exact Ioo_subset_Icc_self h.1.1
  have hJ : R.J ⊆ Icc (-d) d := by
    intro y hy
    have h := R.target (R.a,y) ⟨R.ha,hy⟩
    rw [he] at h
    exact Ioo_subset_Icc_self h.1.2
  exact (isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hI isClosed_Icc)).prod (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal hJ isClosed_Icc))

/-- Common Hölder estimate.
Choose a common exponent and sum the finitely many comparison constants. -/
theorem uniform (A : Flow M) {ι : Type} [Finite ι] {b : ι → Chart M}
    (R : ∀ i, Heights A (b i))
    (ht : ∀ i, ∀ z ∈ closure (R i).I ×ˢ closure (R i).J, (z,(0:ℝ)) ∈ (b i).target) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ i, ∀ u ∈ (R i).I ×ˢ (R i).J, ∀ v ∈ (R i).I ×ˢ (R i).J,
      |(R i).D u.1 u.2 - (R i).D v.1 v.2| ≤ K * dist u v ^ α := by
  let := Fintype.ofFinite ι
  obtain ⟨α,ha,h⟩ := holder A
  choose K hK g using fun i => h ((R i).extend (ht i)) (R i).compact
  have hn (i : ι) := (hK i).le
  have hp : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hn i)
  refine ⟨α,1 + ∑ i, K i,ha,by linarith,?_⟩
  intro i u hu v hv
  have hi : K i ≤ ∑ i, K i := Finset.single_le_sum (f := K) (fun j _ => hn j) (Finset.mem_univ i)
  exact (g i u ⟨subset_closure hu.1,subset_closure hu.2⟩
    v ⟨subset_closure hv.1,subset_closure hv.2⟩).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Flows.Anosov.Flow.Heights
