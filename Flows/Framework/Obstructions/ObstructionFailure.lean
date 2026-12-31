module

public import Flows.Framework.Obstructions.ObstructionTotal
public import Flows.Framework.Obstructions.ObstructionContradictionTests
public import Flows.Framework.Obstructions.ObstructionResidues

/-! # The obstruction to exponential mixing on the suspension -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)


variable {b : Option ℕ → ℝ} {z : ℂ} {n : Option ℕ} {f g : X → ℂ} {D G : ℝ}

variable {a r : ℝ}

variable {k : ℕ}

/-- Uncentered obstruction.
Take a block long enough for contraction. Translate a
single disk to returning frequencies of both alphabets.
A zero with nonzero numerator prevents analytic extension. -/
theorem failure (V : T.Realization) (ht : T.ExponentialTail)
    (h : ∀ x z y v, displacement T.B.shift x z y v = 0) {c : ℝ} (hc : 0 < c) :
    ∃ (b : ℝ) (χ : ℝ → ℝ), Cutoff χ T.c ∧ ¬ ∃ a : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖uncentered V χ (phaseTest T y₀ b) (phaseTest T y₀ (-b)) t - a‖ ≤
        C * Real.exp (-c*t) := by
  let _ := T.countable
  obtain ⟨x₀⟩ := nonempty_of_measure_ne_zero (T.mass.trans_ne one_ne_zero)
  obtain ⟨k,hk,hL⟩ := (long_blocks T).exists
  let S := T.iterate hk
  obtain ⟨a,ha,hi⟩ := (T.iterate_data hk).2.2.2.2.2.2 ht
  have hd := duration_lower S x₀ y₀ h S.lower
  have hd' (i) := S.positive.le.trans (hd i)
  have hm := duration_exp S x₀ y₀ h ha hi
  obtain ⟨b,R,hB,hb,hR,hRa,hu⟩ := disk_with S (duration T x₀ y₀) x₀ hd' ha (hm x₀)
  let r := min R (min 1 (c/2))
  have hr : 0 < r := by unfold r; positivity
  have hrR : r ≤ R := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : r < c := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hc)
  have hu' (n : Option ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :=
    hu n z (Metric.ball_subset_ball hrR hz)
  have hf := hB.family S hd' hm (U := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
    (fun z hz => (show ‖z‖ < r by simpa using hz).le.trans (hrR.trans hRa))
  have hA := total_regular T x₀ y₀ hk h hb ha (hrR.trans hRa) hr1 hi hL hu' hf
  have hD := hf.denominator_regular hL hu' x₀
  obtain ⟨n,z,hn,hz,h₀,h₁⟩ := zeros x₀ hB hL hd hr hu' hf hA
    (total_origin T x₀ y₀ hk hb.zero) r hr
  refine ⟨b (some n),contradiction V y₀ hc hr hrc hn
    ((hA.diff (some n)).analyticOnNhd Metric.isOpen_ball)
    ((hD.diff (some n)).analyticOnNhd Metric.isOpen_ball)
    (show z ∈ Metric.ball 0 r by simpa using hz) h₀ h₁ ?_⟩
  intro w hw hp
  exact reassemble T x₀ y₀ V hk h hb hB hL (some n) hp
    ((show ‖w‖ < r by simpa using hw).le.trans hr1) (hu' _ _ hw)

/-- Proposition 4.6 (Failure of exponential mixing).
For each proposed rate the two phase tests have a common
smooth height cutoff strictly below every roof. A pair
of real components also violates the rate. The bounds
work for every metric on the symbolic past. -/
theorem obstruction (V : T.Realization) (ht : T.ExponentialTail)
    (h : ∀ x z y v, displacement T.B.shift x z y v = 0) {c : ℝ} (hc : 0 < c) :
    ∃ (b : ℝ) (χ : ℝ → ℝ) (P Q : ℝ), Cutoff χ T.c ∧
      (∀ [MetricSpace (ℕ → ι)],
        HolderControl (observable (ι := ι) χ (phaseTest T y₀ b)) T.ζ P ∧
        HolderControl (observable (ι := ι) χ (phaseTest T y₀ (-b))) T.ζ Q) ∧
      (¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖correlation V.D.flow V.towerMeasure (observable χ (phaseTest T y₀ b))
          (observable χ (phaseTest T y₀ (-b))) t‖ ≤ C * Real.exp (-c*t)) ∧
      ∃ (u v : (X × (ℕ → ι)) × ℝ → ℝ) (K L : ℝ),
        Component u (observable χ (phaseTest T y₀ b)) ∧
        Component v (observable χ (phaseTest T y₀ (-b))) ∧
        Measurable u ∧ Measurable v ∧
        (∀ [MetricSpace (ℕ → ι)], HolderControl u T.ζ K ∧ HolderControl v T.ζ L) ∧
        ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          |correlation V.D.flow V.towerMeasure u v t| ≤ C * Real.exp (-c*t) := by
  obtain ⟨b,χ,hχ,hn⟩ := failure T y₀ V ht h hc
  obtain ⟨P,hP⟩ := observable_holder T y₀ b hχ
  obtain ⟨Q,hQ⟩ := observable_holder T y₀ (-b) hχ
  exact ⟨b,χ,P,Q,hχ,fun [_] => ⟨hP,hQ⟩,centered_obstruction V y₀ hn,real_obstruction V y₀ hχ hn⟩

end
end Flows.Framework.YoungStructure.Obstruction
