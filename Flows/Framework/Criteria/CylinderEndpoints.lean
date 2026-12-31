module

public import Flows.Framework.Criteria.CylinderSum
public import Flows.Framework.Criteria.DisplacementMeasures
public import Flows.Framework.Visits.VisitFamily

/-! # Triple measures at the last cylinder above the threshold -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Cylinders
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {width : List ι → ℝ} {r η C c K lam : ℝ} {m : Measure Y}

/-- A pair measure for one word. Its two
endpoint estimates use the mass of the same cylinder. Only the
first displacement depends on the anchor z. -/
structure WordPair (T : YoungStructure ψ X Y ι) (m : Measure Y) (width : List ι → ℝ)
    (r η C c K : ℝ) (w : List ι) (τ : Measure (Triple X)) : Prop where
  mass : τ univ = 1
  factor : ∀ᵐ p ∂τ, (p.2.2 : ℝ) = width w / r
  first : ∀ A : Set X, MeasurableSet A →
    T.ν (wordStrip T.F T.A w) * τ {p | p.1 ∈ A} ≤
      ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A w)
  second : ∀ A : Set X, MeasurableSet A →
    T.ν (wordStrip T.F T.A w) * τ {p | p.2.1 ∈ A} ≤
      ENNReal.ofReal K * T.ν (A ∩ wordStrip T.F T.A w)
  lower : ENNReal.ofReal c ≤
    (τ.prod (m.prod m)) {p | c * r ≤
      |displacement T.B.shift p.1.1 p.1.2.1 p.2.1 p.2.2|}
  size : ∀ z ∈ wordStrip T.F T.A w, ∀ᵐ p ∂τ, ∀ y v : Y,
    |displacement T.B.shift z p.1 y v| ≤ C * r * (p.2.2 : ℝ) * dist y v ^ η ∧
    |displacement T.B.shift p.1 p.2.1 y v| ≤ C * r * dist y v ^ η

/-- Triple measures indexed by the stopping sets.
The sum agrees with a single term on the full set of tracks. -/
def exitMeasures (T : YoungStructure ψ X Y ι) (width : List ι → ℝ) (r : ℝ)
    (τ : List ι → Measure (Triple X)) : TripleMeasures X :=
  fun z => Measure.sum fun w => (exitSet T width r w).indicator (fun _ => τ w) z

variable (T : YoungStructure ψ X Y ι) (width : List ι → ℝ) (r : ℝ)
    (τ : List ι → Measure (Triple X))

/-- Evaluation on a test set. The dependence on
the anchor enters only through the countable family of stopping sets. -/
theorem exit_eval (A : Set (Triple X)) (z : X) :
    exitMeasures T width r τ z A =
      ∑' w, (exitSet T width r w).indicator (fun _ => τ w A) z := by
  let _ := T.countable
  rw [exitMeasures,Measure.sum_apply_of_countable]
  apply tsum_congr
  intro w
  by_cases h : z ∈ exitSet T width r w <;> simp [h]

/-- Measurability. Each term in the sum is a
constant restricted to a measurable set. -/
theorem exit_eval_measurable (A : Set (Triple X)) :
    Measurable fun z => exitMeasures T width r τ z A := by
  let _ := T.countable
  simp_rw [exit_eval]
  exact Measurable.tsum fun w =>
    measurable_const.indicator (exit_measurable T width r w)

/-- Integration in the anchor. The exceptional
set of anchors requires no special choice of measure. -/
theorem exit_integral (A : Set (Triple X)) :
    (∫⁻ z, exitMeasures T width r τ z A ∂T.ν) =
      ∑' w, T.ν (exitSet T width r w) * τ w A := by
  let _ := T.countable
  simp_rw [exit_eval]
  rw [lintegral_tsum (fun w =>
    (measurable_const.indicator (exit_measurable T width r w)).aemeasurable)]
  apply tsum_congr
  intro w
  rw [lintegral_indicator (exit_measurable T width r w),setLIntegral_const,mul_comm]

variable {T width r}

/-- Reduction to one word. On every track there
is exactly one active term in the sum. -/
theorem exit_reduction (hs : Sizes width lam) (hr : 0 < r) (hu : r ≤ 1) :
    ∀ᵐ z ∂T.ν, ∃ w, z ∈ exitSet T width r w ∧ exitMeasures T width r τ z = τ w := by
  filter_upwards [tracks T] with z hz
  obtain ⟨p,hp⟩ := hz
  obtain ⟨n,hn⟩ := hp.exit hs hr hu
  refine ⟨p n,hn,?_⟩
  ext A
  rw [exit_eval,tsum_eq_single (p n),indicator_of_mem hn]
  exact fun w hw => indicator_of_notMem (fun h => hw (hp.unique_exit hs h hn)) _

end
end Flows.Framework.Cylinders
