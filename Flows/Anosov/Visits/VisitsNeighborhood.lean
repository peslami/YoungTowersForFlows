module

public import Flows.Anosov.Visits.VisitsPlateau

/-! # Stable and time neighborhoods of a normalized arc -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ ξ : Measure M} {U : Set M} {r ν : ℝ}

/-- Arc neighborhood.
Specify the two extra coordinates and the short displacement onto a stable plaque. -/
structure ArcNeighborhood (A : Flow M) (μ ξ : Measure M) (U : Set M) (r ν : ℝ) where
  b : Chart M
  R : Heights A b
  m : Measure (ℝ × ℝ)
  α : Measure ℝ
  β : Measure ℝ
  [fm : IsFiniteMeasure m]
  [fa : IsFiniteMeasure α]
  [fb : IsFiniteMeasure β]
  H : ℝ × ℝ → ℝ
  c : ℝ
  C : ℝ
  inside : InBox μ b m
  density : Density m α β R.I R.J H c C
  Q : Set ℝ
  V : Set ℝ
  T : Set ℝ
  γ : ℝ → M
  inI : Q ⊆ R.I
  inJ : V ⊆ R.J
  mq : MeasurableSet Q
  mv : MeasurableSet V
  mt : MeasurableSet T
  pq : α Q ≠ 0
  pv : β V ≠ 0
  pt : volume T ≠ 0
  coords : MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target
  reference : AEMeasurable γ (α.restrict Q)
  normalized : ξ = arcMeasure α Q γ
  range : MapsTo (strong R) ((Q ×ˢ V) ×ˢ T) U
  stable : ∀ z ∈ (Q ×ˢ V) ×ˢ T, ∃ a : ℝ, |a| ≤ r ∧
    ∀ s : ℝ, 0 ≤ s → dist (A.act s (A.act a (strong R z))) (A.act s (γ z.1.1)) ≤ r*exp (-ν*s)

/-- Transfer of a sublevel set.
Control the improper integral after a short stable displacement and a bounded change of time. -/
theorem ArcNeighborhood.transfer (N : ArcNeighborhood A μ ξ U r ν)
    {D η : ℝ} (hF : Framework.HolderControl F η B) (he : 0 < η) (hr : 0 ≤ r) (hν : 0 < ν)
    (hu : MeasurableSet U) (hm : 0 < ξ {y | improper A F y ≤ ENNReal.ofReal D}) :
    0 < μ {y | y ∈ U ∧ improper A F y ≤
      ENNReal.ofReal (exp (2*B*r + B*r^η*(ν*η)⁻¹)) * ENNReal.ofReal D} := by
  let := N.fm
  let := N.fa
  let := N.fb
  rw [N.normalized] at hm
  have hc := hF.continuous he
  have hmeas (D : ℝ≥0∞) := measurableSet_le (improper_measurable A hc) (measurable_const (a := D))
  refine positive_thickening N.R N.inside N.density N.inI N.inJ N.mq N.mv N.mt N.pq
    N.pv N.pt N.coords N.reference (hmeas _) ?_ hm ?_
  · exact hu.inter (hmeas _)
  intro z hz hy
  refine ⟨N.range hz,le_trans ?_ (mul_le_mul_right hy _)⟩
  apply improper_le
  intro t ht
  obtain ⟨a,ha,h⟩ := N.stable z hz
  have hs := (abs_le.mp (Passage.shifted hF he A (strong N.R z) t a)).1
  have hs' := le_of_abs_le (Passage.together hF he ht hr hν (Or.inl rfl)
    (p := A.act a (strong N.R z)) (q := N.γ z.1.1) (fun s hs => h s hs.1))
  have h' := mul_le_mul_of_nonneg_left ha (by have := hF.nonneg; positivity : 0 ≤ 2*B)
  unfold Passage.observation at hs hs'
  unfold total
  linarith only [hs,hs',h']

end Flows.Anosov.Visits
