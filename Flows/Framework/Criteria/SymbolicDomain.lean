module

public import Flows.Framework.Criteria.SymbolicMetric

/-! # A domain closed under the shift and every prepend

Add all finite prefixes to the full-measure domain of the original
realization. The limit at each added past is obtained by finitely many
applications of stable contractions.
-/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.YoungStructure.Realization
open Past
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)

/-- Retained pasts. Some finite shift must
belong to the original domain of convergence. -/
def retained : Set (ℕ → ι) := {a | ∃ n : ℕ, tail^[n] a ∈ V.good}

/-- Measurable domain. Each finite shift is measurable. -/
theorem retained_borel : MeasurableSet V.retained := by
  simp only [retained, ofPred_exists]
  exact MeasurableSet.iUnion fun n => (measurable_tail.iterate n) V.borel

/-- Full measure. Every original past is retained. -/
theorem retained_full : ∀ᵐ a ∂V.E.m.snd, a ∈ V.retained :=
  V.full.mono fun _ ha => ⟨0,ha⟩

/-- Nonempty domain. Use mass one to obtain a
starting past for the symbolic construction. -/
theorem retained_nonempty : Nonempty V.retained := by
  have h := Measure.restrict_eq_self_of_ae_mem V.retained_full
  have he := V.E.mass
  conv_lhs at he => rw [← h,Measure.restrict_apply_univ]
  exact (nonempty_of_measure_ne_zero (he.trans_ne one_ne_zero)).to_subtype

/-- Shift stability. At a past in the original
domain use its shift stability, otherwise remove the first symbol. -/
theorem tail_mem : MapsTo tail V.retained V.retained := by
  rintro a ⟨_|n,ha⟩
  · exact ⟨0,V.invariant ha⟩
  · exact ⟨n,ha⟩

/-- Symbolic stable branches. Adding one symbol
requires only one more shift to reach the original domain. -/
def push (i : ι) (a : V.retained) : V.retained :=
  ⟨prepend i a.val, by
    obtain ⟨n,hn⟩ := a.property
    exact ⟨n+1,hn⟩⟩

/-- Convergence after adding prefixes. At each step
the most recent symbol acts on the limit for the shifted past. -/
theorem retained_limit (a : V.retained) :
    ∃ y, Tendsto (fun n => T.B.prefix (pastWord a.val n) T.start) atTop (𝓝 y) := by
  obtain ⟨a,n,hn⟩ := a
  induction n generalizing a with
  | zero => exact ⟨_,V.limit a hn T.start⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (tail a) hn
    have h := T.stable_contraction.extend hy (a 0)
    have he : prepend (a 0) (tail a) = a := by funext j; cases j <;> rfl
    rw [he] at h
    exact ⟨_,h⟩

/-- Projection on the enlarged domain. Use the
unique limit of the stable compositions. -/
noncomputable def project (a : V.retained) : Y := (V.retained_limit a).choose

/-- Agreement on the original domain. Both projections
are limits of the same sequence. -/
theorem project_eq (a : V.retained) (ha : a.val ∈ V.good) : V.project a = V.π a.val :=
  tendsto_nhds_unique (V.retained_limit a).choose_spec (V.limit _ ha T.start)

/-- Geometric image of a prepend. This identity holds
at every retained past, for every symbol. -/
theorem project_push (i : ι) (a : V.retained) :
    V.project (V.push i a) = T.B.stable i (V.project a) :=
  tendsto_nhds_unique (V.retained_limit (V.push i a)).choose_spec
    (T.stable_contraction.extend (V.retained_limit a).choose_spec i)

/-- Measurability of the projection. Finite
compositions depend on a finite word in a countable alphabet. -/
theorem project_measurable : Measurable V.project := by
  let _ := T.countable
  let _ := T.symbols
  let _ : BorelSpace Y := T.past.1
  have h (n : ℕ) : Measurable fun a : V.retained => T.B.prefix (pastWord a.val n) T.start :=
    (measurable_of_countable (fun w : Fin n → ι => T.B.prefix (List.ofFn w) T.start)).comp
      ((word_measurable n).comp measurable_subtype_coe)
  exact measurable_of_tendsto_metrizable h
    (tendsto_pi_nhds.mpr fun a => (V.retained_limit a).choose_spec)

end Flows.Framework.YoungStructure.Realization
