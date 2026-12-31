module

public import Flows.Framework.ReturnMaps.MapPasts

/-! # Infinite pasts on a stable plaque

The diameter estimate applies to whole words. Individual branches
need only be continuous, and the diameters need no summable bound.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework
open Tower Past
variable {Y ι : Type*} [MetricSpace Y]

/-- Shrinking stable images. The head of a
word is the most recent return and acts last on the plaque. -/
structure ShrinkingPlaque (Y ι : Type*) [MetricSpace Y] where
  e : ι → Y → Y
  continuous : ∀ i, Continuous (e i)
  δ : ℕ → ℝ
  decay : Tendsto δ atTop (𝓝 0)
  bound : ∀ (w : List ι) (y z : Y), dist (w.foldr e y) (w.foldr e z) ≤ δ w.length

namespace ShrinkingPlaque
variable (D : ShrinkingPlaque Y ι)

/-- Finite projection. Start with the chosen
stable coordinate before the earliest of the specified returns. -/
def approx (a : ℕ → ι) (n : ℕ) (y : Y) := (pastWord a n).foldr D.e y

/-- Nested images. Extra symbols change only the
initial coordinate for the shorter word. -/
theorem nested (a : ℕ → ι) {n m : ℕ} (h : n ≤ m) (y : Y) :
    ∃ z, D.approx a m y = D.approx a n z := by
  induction h generalizing y with
  | refl => exact ⟨y,rfl⟩
  | @step m _ ih =>
    simpa only [approx,word_succ,List.foldr_append,List.foldr_cons,List.foldr_nil]
      using ih (D.e (a m) y)

/-- Uniform comparison. The bound is independent
of the two initial coordinates and both truncation lengths. -/
theorem compare {a b : ℕ → ι} {n m k : ℕ} (hab : a ∈ PiNat.cylinder b n)
    (hm : n ≤ m) (hk : n ≤ k) (y z : Y) :
    dist (D.approx a m y) (D.approx b k z) ≤ D.δ n := by
  obtain ⟨v,hv⟩ := D.nested a hm y
  obtain ⟨u,hu⟩ := D.nested b hk z
  have he : pastWord a n = pastWord b n :=
    congrArg List.ofFn (funext fun i : Fin n => PiNat.mem_cylinder_iff.mp hab i i.isLt)
  rw [hv,hu,approx,approx,he]
  simpa only [pastWord,List.length_ofFn] using D.bound (pastWord b n) v u

variable [CompleteSpace Y]

/-- Existence. A fixed common prefix controls
every longer truncation. -/
theorem converges (a : ℕ → ι) (y : Y) :
    ∃ z, Tendsto (fun n => D.approx a n y) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (D.decay.eventually (gt_mem_nhds hε)).exists
  exact ⟨n,fun m hm => (D.compare (by simp) hm le_rfl y y).trans_lt hn⟩

/-- Stable projection. A reference coordinate
selects the approximating sequence. -/
noncomputable def project (y : Y) (a : ℕ → ι) := (D.converges a y).choose

/-- Uniform approximation. The same limit works
for every starting point. -/
theorem error_bound (a : ℕ → ι) (n : ℕ) (y z : Y) :
    dist (D.approx a n z) (D.project y a) ≤ D.δ n := by
  exact le_of_tendsto (tendsto_const_nhds.dist (D.converges a y).choose_spec)
    ((eventually_ge_atTop n).mono fun _ h => D.compare (by simp) le_rfl h z y)

/-- Independence of the initial coordinate. The
diameter bound tends to zero along the full sequence. -/
theorem limit (a : ℕ → ι) (y z : Y) :
    Tendsto (fun n => D.approx a n z) atTop (𝓝 (D.project y a)) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds D.decay
      (fun _ => dist_nonneg) (fun n => D.error_bound a n y z))

/-- Return identity. A new head acts on the
limit by continuity on the corresponding plaque. -/
theorem push (y : Y) (i : ι) (a : ℕ → ι) :
    D.project y (prepend i a) = D.e i (D.project y a) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((D.limit (prepend i a) y y).comp (tendsto_add_atTop_nat 1))
    (((D.continuous i).tendsto _).comp (D.limit a y y))
  exact Eventually.of_forall fun n => by simp only [comp_apply,approx,word_prepend,List.foldr_cons]

/-- Continuity of the projection. Two limiting
points in a common cylinder retain its diameter bound. -/
theorem continuous_project [TopologicalSpace ι] [DiscreteTopology ι] (y : Y) :
    Continuous (D.project y) := by
  refine continuous_iff_continuousAt.mpr fun b => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (D.decay.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(PiNat.isOpen_cylinder _ b n).mem_nhds (by simp)] with a ha
  refine lt_of_le_of_lt ?_ hn
  exact le_of_tendsto ((D.limit a y y).dist (D.limit b y y))
    ((eventually_ge_atTop n).mono fun _ h => D.compare ha h h y y)

end ShrinkingPlaque
end Flows.Framework
