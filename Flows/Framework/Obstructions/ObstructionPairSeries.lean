module

public import Flows.Framework.Obstructions.ObstructionPairing
public import Flows.Framework.Obstructions.ObstructionIntegral

/-! # Pairing the transfer series with a bounded test -/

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

/-- Pairing in the half-plane of convergence.
A geometric sequence dominates the integrals, including
when the test bound holds only almost everywhere. -/
theorem pair (ht : Long T) {u : ι → ℂ} (hu : Close T u)
    (hs : Size T u r) (hr : 0 ≤ r) (hr' : r < 1) (hf : Measurable f)
    (hc : Control T f D) (hg : Measurable g) (hG : 0 ≤ G) (hg' : ∀ᵐ x ∂T.ν, ‖g x‖ ≤ G) :
    denominator T x₀ u *
      (∑' m : ℕ, ∫ x, (transfer T u)^[m] f x * g x ∂T.ν) =
      ∫ x, numerator T x₀ u f x * g x ∂T.ν := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have hm (m : ℕ) : Measurable ((transfer T u)^[m] f) := by
    induction m with
    | zero => exact hf
    | succ m ih =>
      rw [iterate_succ_apply']
      exact measurable_transfer T _ ih
  have hb := ((hasSum_geometric_of_lt_one hr hr').mul_right D).mul_right G
  have hw := hs.power hc.bound
  have he : HasSum (fun m : ℕ => ∫ x, (transfer T u)^[m] f x * g x ∂T.ν)
      (∫ x, (∑' m : ℕ, (transfer T u)^[m] f x) * g x ∂T.ν) := by
    refine hasSum_integral_of_dominated_convergence (F := fun m x => (transfer T u)^[m] f x * g x)
      (fun m _ => r^m*D*G) (fun m => ((hm m).mul hg).aestronglyMeasurable)
      (fun m => ?_) (.of_forall fun _ => hb.summable) (integrable_const _) ?_
    · filter_upwards [hg'] with x hx
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hw m x) hG)
    exact .of_forall fun x => (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr hr').mul_right D) (fun m => hw m x)).hasSum.mul_right _
  rw [he.tsum_eq,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [hc.quotient x₀ ht hu hs hr hr',mul_assoc]

/-- Complete arrival sequence.
The index zero is the constant term that supplements
the series of strictly positive returns. -/
def arrival (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (j : ℕ) :=
  ∫ x, initial T y₀ z x * terminal T y₀ b n z j x ∂T.ν

/-- Complete blocks followed by a residual word.
Apply duality with the grouped clock. The residual term
is evaluated at the terminal future of the complete blocks. -/
theorem paired_arrival (hk : 0 < k)
    (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b)
    (hB : Returns (duration (T.iterate hk) x₀ y₀) b)
    (n : Option ℕ) (hz : 0 < z.re) (hr : ‖z‖ ≤ 1) (m j : ℕ) :
    arrival T y₀ b n z (k*m+j) =
      ∫ x, (transfer (T.iterate hk) (wave (duration (T.iterate hk) x₀ y₀) b n z))^[m]
        (initial T y₀ z) x * terminal T y₀ b n z j x ∂T.ν := by
  obtain ⟨_,_,hg⟩ := terminal_right T x₀ y₀ h hb n j hz hr
  obtain ⟨_,_,hc⟩ := initial_control T y₀
  refine Eq.trans ?_ (forward (T.iterate hk) x₀ y₀ h hB n hz (initial_measurable T y₀ z)
    (hc z hr).bound (terminal_measurable T y₀ b n z j) hg m)
  unfold arrival
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only [terminal,elapsedPhase]
  rw [cost_iterate,cost_add,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [show (T.iterate hk).F^[m] x = T.F^[k*m] x from
      congrFun (iterate_mul T.F k m).symm x,
    show T.F^[k*m+j] x = T.F^[j] (T.F^[k*m] x) by
    rw [← iterate_add_apply,add_comm]]
  ring

end
end Flows.Framework.YoungStructure.Obstruction
