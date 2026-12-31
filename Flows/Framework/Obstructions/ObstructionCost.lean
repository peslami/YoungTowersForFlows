module

public import Flows.Framework.Obstructions.ObstructionDual
public import Flows.Framework.Obstructions.ObstructionContinuationPhase

/-! # Elapsed time after a change of origins -/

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

/-- Corrected elapsed time.
The correction is added at the initial point and subtracted
at the final one. -/
def cost (k : ℕ) (x : X) :=
  elapsed T.F T.B.timeS k x + correction T y₀ x - correction T y₀ (T.F^[k] x)

/-- Measurable time sums. -/
theorem cost_measurable (k : ℕ) : Measurable (cost T y₀ k) := by
  have hm : Measurable (correction T y₀) :=
    T.shift.comp (measurable_id.prodMk measurable_const)
  have hf := T.strips.invariant.measurable
  exact ((measurable_elapsed hf T.timeS k).add hm).sub (hm.comp (hf.iterate k))

/-- Splitting a corrected time. -/
theorem cost_add (k j : ℕ) (x : X) :
    cost T y₀ (k+j) x = cost T y₀ k x + cost T y₀ j (T.F^[k] x) := by
  unfold cost
  rw [elapsed_split]
  rw [show T.F^[k+j] x = T.F^[j] (T.F^[k] x) by rw [← iterate_add_apply,add_comm]]
  ring

/-- Corrected time on an inverse branch. -/
theorem cost_one (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (i : ι) (x : X) (hx : x ∈ T.A i) : cost T y₀ 1 x = duration T x₀ y₀ i := by
  simp [cost,elapsed,roof T x₀ y₀ h i x hx]

/-- Lower bound and return of the phases.
Take a full set which works simultaneously for every length.
There is no condition on the complement of the departure strips. -/
theorem cost_full (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) :
    ∀ᵐ x ∂T.ν, ∀ k : ℕ, k*T.c ≤ cost T y₀ k x ∧
      Tendsto (fun j => Complex.exp (-(b (some j) : ℂ)*Complex.I*cost T y₀ k x))
        atTop (𝓝 1) := by
  apply ae_all_iff.mpr
  intro k
  induction k with
  | zero => simp [cost,elapsed]
  | succ k ih =>
    filter_upwards [T.strips.cover,T.strips.invariant.quasiMeasurePreserving.ae ih] with x hx hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [add_comm k,cost_add,cost_one T x₀ y₀ h i x hi,iterate_one]
    constructor
    · push_cast
      linarith [duration_lower T x₀ y₀ h T.lower i,hf.1]
    · simp_rw [Complex.ofReal_add,mul_add,Complex.exp_add]
      simpa only [one_mul] using (hb.limit i).mul hf.2

/-- Costs of grouped returns.
The correction telescopes at block boundaries. -/
theorem cost_iterate {k : ℕ} (hk : 0 < k) (j : ℕ) (x : X) :
    cost (T.iterate hk) y₀ j x = cost T y₀ (k*j) x := by
  change elapsed (T.F^[k]) (elapsed T.F T.B.timeS k) j x + correction T y₀ x -
    correction T y₀ ((T.F^[k])^[j] x) = _
  rw [elapsed_blocks,← iterate_mul]
  rfl

end
end Flows.Framework.YoungStructure.Obstruction
