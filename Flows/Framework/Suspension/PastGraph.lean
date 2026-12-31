module

public import Flows.Framework.Suspension.RectangleInverse
public import ErgodicTheory.NaturalExtension.Coding

/-! # Borel graph of the recovered past

A candidate limit belongs to the coordinate space itself and must
satisfy the geometric bound for every prefix. Projecting this graph
is injective even when the metric space is incomplete.
-/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.Past.StableContraction
variable {X Y ι : Type*} [MetricSpace Y] {B : BranchData X Y ι} {lam : ℝ}

/-- Geometric graph. The starting point is
fixed while the sequence and the candidate limit vary. -/
def graph (B : BranchData X Y ι) (lam : ℝ) (y : Y) : Set ((ℕ → ι) × Y) :=
  {p | ∀ n : ℕ, dist (B.prefix (pastWord p.1 n) y) p.2 ≤ lam ^ n}

/-- Convergence on the graph. The error bound
tends to zero. -/
theorem graph_limit (hc : StableContraction B lam) {y z : Y} {u : ℕ → ι}
    (h : (u,z) ∈ graph B lam y) :
    Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.nonneg hc.strict) (fun _ => dist_nonneg) h

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- Measurability of the graph. Each inequality
uses only a finite word and the proposed limit. -/
theorem measurable_graph (B : BranchData X Y ι) (lam : ℝ) (y : Y) :
    MeasurableSet (graph B lam y) := by
  simp only [graph,ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hw : Measurable fun p : (Fin n → ι) × Y => B.prefix (List.ofFn p.1) y :=
    measurable_from_prod_countable_right fun w => measurable_const (a := B.prefix (List.ofFn w) y)
  have hf : Measurable fun p : (ℕ → ι) × Y => B.prefix (pastWord p.1 n) y :=
    hw.comp (((word_measurable n).comp measurable_fst).prodMk measurable_snd)
  exact measurableSet_le (hf.dist measurable_snd) measurable_const

/-- Borel decoder. Off the projection of the
graph the decoder can take the fixed starting value. -/
theorem decoder [StandardBorelSpace Y] (hc : StableContraction B lam) (y : Y) :
    ∃ π : (ℕ → ι) → Y, Measurable π ∧ ∀ u z, (u,z) ∈ graph B lam y → π u = z := by
  have hi : InjOn Prod.fst (graph B lam y) := by
    rintro ⟨u,z⟩ hz ⟨v,w⟩ hw (h : u = v)
    subst v
    exact Prod.ext rfl (tendsto_nhds_unique (hc.graph_limit hz) (hc.graph_limit hw))
  obtain ⟨π,hπ,h⟩ := factor_on_injection (measurable_graph B lam y) measurable_fst hi
    measurable_snd (fun _ => y) measurable_const
  exact ⟨π,hπ,fun u z => h (u,z)⟩

end Flows.Framework.Past.StableContraction
