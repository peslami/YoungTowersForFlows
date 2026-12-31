module

public import Flows.Anosov.Plante.PlanteAverages

/-! # Transverse mass from normalized counts -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

section
open Cover
variable (B : G.Cover) (Q R : G.Square) (a : Axis) (S : Set (G.level 0))

/-- Normalized count.
Divide the marked label count by the total for the reference cover. -/
def Cover.ratio (n : ℕ) : ℝ := B.base.count Q a n S / (B.total a n : ℝ)

/-- Transverse mass.
Take the common limit of averages of normalized counts. -/
def Cover.mass := limUnder (Ultrafilter.of (atTop : Filter ℕ)) (average (B.ratio Q a S))

/-- Bounds on the normalized count.
Use the comparison estimate for the given square. -/
theorem Cover.ratio_bounds :
    ∃ C : ℝ, ∀ n, B.ratio Q a S n ∈ Icc 0 C := by
  obtain ⟨D,hD⟩ := B.bound a Q 0
  refine ⟨D,fun n => ⟨by unfold ratio; positivity,?_⟩⟩
  have hp : 0 < (B.total a n : ℝ) := by exact_mod_cast B.total_positive a n
  apply (div_le_iff₀ hp).mpr
  exact_mod_cast (B.base.count_mono Q a n (subset_univ S)).trans (hD n)

/-- Average identity.
Apply existence for bounded nonnegative sequences. -/
theorem Cover.has_average : HasAverage (B.ratio Q a S) (B.mass Q a S) :=
  HasAverage.bounded (B.ratio_bounds Q a S).choose_spec

/-- Nonnegativity.
Compare the sequence with zero. -/
theorem Cover.nonneg : 0 ≤ B.mass Q a S := by
  obtain ⟨C,hC⟩ := B.ratio_bounds Q a S
  exact (HasAverage.const 0).mono (B.has_average Q a S) (fun n => (hC n).1)

/-- Negligible fixed count.
Use divergence of the total. -/
theorem Cover.decays (c : ℝ) : HasAverage (fun n => c / (B.total a n : ℝ)) 0 :=
  HasAverage.of_tendsto (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (B.diverges a)))

/-- Comparison by projections.
The two possible extra endpoint labels have vanishing contribution. -/
theorem Cover.projection {U V : Set (G.level 0)}
    (h : Q.coord a '' (Q.region ∩ U) ⊆ Q.coord a '' (Q.region ∩ V)) :
    B.mass Q a U ≤ B.mass Q a V := by
  rw [← add_zero (B.mass Q a V)]
  refine (B.has_average Q a U).le ((B.has_average Q a V).add (B.decays a 2)) ?_
  filter_upwards [B.base.compare Q a] with n hn
  unfold ratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn U V h) (by positivity)

/-- Monotonicity under inclusion.
Use inclusion of the projections. -/
theorem Cover.monotone {U V : Set (G.level 0)} (h : U ⊆ V) :
    B.mass Q a U ≤ B.mass Q a V :=
  B.projection Q a (image_mono (inter_subset_inter_right _ h))

/-- Normalization across the cover.
The extra unit in the total has vanishing contribution. -/
theorem Cover.unit : (∑ Q ∈ B.pieces, B.mass Q a univ) = 1 := by
  have ha := HasAverage.sum B.pieces (f := fun Q => B.ratio Q a univ)
    (g := fun Q => B.mass Q a univ) (fun Q _ => B.has_average Q a univ)
  have hh := ha.add (B.decays a 1)
  rw [add_zero] at hh
  refine hh.unique ?_
  convert HasAverage.const 1 using 1
  funext n
  have hp : 0 < (B.total a n : ℝ) := by exact_mod_cast B.total_positive a n
  unfold ratio
  rw [← Finset.sum_div,← add_div,div_eq_iff hp.ne',one_mul,total,Nat.cast_add,
    Nat.cast_one,Nat.cast_sum,add_comm]

/-- Empty set.
There are no marked labels. -/
theorem Cover.empty : B.mass Q a ∅ = 0 := by
  refine (B.has_average Q a ∅).unique ?_
  convert HasAverage.const 0 using 1
  funext n
  simp [ratio,Square.count,Square.labels]

/-- Single label.
The count is bounded by one. -/
theorem Cover.singleton (t : ℝ) : B.mass Q a ((Q.coord a) ⁻¹' {t}) = 0 := by
  refine le_antisymm ((B.has_average Q a _).mono (B.decays a 1) ?_) (B.nonneg Q a _)
  intro n
  have hs : B.base.labels Q a n ((Q.coord a) ⁻¹' {t}) ⊆ {t} := by
    rintro _ ⟨x,⟨_,_,ht⟩,rfl⟩
    exact ht
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (ncard_le_ncard hs).trans_eq (ncard_singleton t)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
