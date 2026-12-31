module

public import Flows.Framework.Obstructions.ObstructionPairSeries
public import Flows.Framework.Obstructions.ObstructionContradiction
public import Flows.Framework.Obstructions.ObstructionResidues

/-! # Reassembly of the arrival series -/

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

/-- Grouping the arrival series.
The phase factors cancel at time zero. All remaining
terms are summable by the lower bound on the roof. -/
theorem arrivals (V : T.Realization) (hk : 0 < k) (b : Option ℕ → ℝ)
    (n : Option ℕ) (hz : 0 < z.re) :
    (1 + ∑' j : ℕ, ∫ x, arrivalTerm T.F T.B.timeS (phaseTest T y₀ (b n))
      (phaseTest T y₀ (-(b n))) (parameter b n z) j x ∂T.ν) =
    ∑ j ∈ Finset.range k, ∑' m : ℕ, arrival T y₀ b n z (k*m+j) := by
  have he (j : ℕ) : arrival T y₀ b n z (j+1) =
      ∫ x, arrivalTerm T.F T.B.timeS (phaseTest T y₀ (b n))
        (phaseTest T y₀ (-(b n))) (parameter b n z) j x ∂T.ν :=
    integral_congr_ae (.of_forall fun x => cancel T y₀ b n z _ x)
  have hw : 0 < (parameter b n z).re := by simpa [parameter] using hz
  have hs : Summable (arrival T y₀ b n z) := by
    apply summable_cons
    simp_rw [he]
    exact summable_arrivals V (phaseTest_measurable _ _ _) (phaseTest_bound _ _ _)
      (phaseTest_measurable _ _ _) (phaseTest_bound _ _ _) hw
  have h0 : arrival T y₀ b n z 0 = 1 := by
    simp only [arrival,cancel,elapsed,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      mul_one,iterate_zero_apply,phaseTest_cancel]
    simp [integral_const,Measure.real,T.mass]
  rw [← residues hk hs,hs.tsum_eq_zero_add,h0]
  simp_rw [he]

/-- Complete numerator.
Sum over all residual words shorter than one block. -/
def total (hk : 0 < k) (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range k, residual T x₀ y₀ hk b n z j

/-- Scalar identity for all returns.
The denominator is common to all residues. This
identity holds for the original, ungrouped tower. -/
theorem reassemble (V : T.Realization) (hk : 0 < k)
    (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b)
    (hB : Returns (duration (T.iterate hk) x₀ y₀) b)
    (ht : Long (T.iterate hk))
    (n : Option ℕ) (hz : 0 < z.re) (hr : ‖z‖ ≤ 1)
    (hu : Close (T.iterate hk) (wave (duration (T.iterate hk) x₀ y₀) b n z)) :
    denominator (T.iterate hk) x₀ (wave (duration (T.iterate hk) x₀ y₀) b n z) *
    (1 + ∑' j : ℕ, ∫ x, arrivalTerm T.F T.B.timeS (phaseTest T y₀ (b n))
      (phaseTest T y₀ (-(b n))) (parameter b n z) j x ∂T.ν) =
    total T x₀ y₀ hk b n z := by
  rw [arrivals T y₀ V hk b n hz,Finset.mul_sum,total]
  have hd := duration_lower (T.iterate hk) x₀ y₀ h (T.iterate hk).lower
  obtain ⟨r,hp,hr',hs⟩ := right (T.iterate hk) hd b n hz
  obtain ⟨_,_,hc⟩ := initial_control (T.iterate hk) y₀
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨G,hG,hg⟩ := terminal_right T x₀ y₀ h hb n j hz hr
  simp_rw [paired_arrival T x₀ y₀ hk h hb hB n hz hr]
  exact pair (T.iterate hk) x₀ ht hu hs hp hr' (initial_measurable T y₀ z)
    (hc z hr) (terminal_measurable T y₀ b n z j) hG hg

end
end Flows.Framework.YoungStructure.Obstruction
