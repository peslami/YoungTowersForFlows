module

public import Flows.Framework.Recovery.PastTransport

/-! # Approximation by plaque means and telescoping differences -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Transport of integrable profiles.
Apply invariance on the base and translation invariance on each height line. -/
theorem transport_integrable (hi : Integrable (uncurry U) (V.E.m.prod volume)) (n : ℕ) :
    Integrable (uncurry (V.transported U n)) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have he := (V.E.inverse_preserves.iterate n).skew_product (μc := (volume : Measure ℝ))
    (g := fun p s => s + elapsed tail V.previousTime n p.2)
    (measurable_snd.add ((measurable_elapsed measurable_tail V.measurable_previousTime n).comp
      (measurable_snd.comp measurable_fst)))
    (Eventually.of_forall fun p =>
      (measurePreserving_add_right volume (elapsed tail V.previousTime n p.2)).map_eq)
  exact he.integrable_comp_of_integrable hi

variable {A : ℕ → (ℕ → ι) → ℝ → ℝ} {B : ℕ → ℝ}

/-- Limit of observations.
The translated error controls the discrepancy uniformly in time and
over all measurable test functions with the same absolute bound. -/
theorem mean_limit (ha : 0 < a) (hm : Measurable (uncurry U))
    (hi : Integrable (uncurry U) (V.E.m.prod volume))
    (hA : ∀ n, Measurable (uncurry (A n)))
    (hI : ∀ n, Integrable (uncurry (A n)) (V.E.m.snd.prod volume))
    (he : ∀ n, ∀ᵐ p ∂V.E.m, WeightedHeight (fun s => V.transported U n p s - A n p.2 s)
      a (elapsed tail V.previousTime n p.2) (B n))
    (hB : Tendsto B atTop (𝓝 0)) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    Tendsto (fun n => V.pastObservation (A n) t g) atTop (𝓝 (V.jointObservation U t g)) := by
  obtain ⟨C,_,hc⟩ := V.joint_bound ha
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => C*B n*|L|) ?_ ?_
  · intro n
    rw [dist_comm,Real.dist_eq,← V.joint_transport hm n t hg,← V.joint_past (hI n) t hg hb,
      ← V.joint_sub (V.transport_integrable hi n) (V.lift_integrable (hI n)) t hg hb]
    exact hc (fun p s => V.transported U n p s - A n p.2 s) (fun p => elapsed tail V.previousTime n p.2) _
      ((V.measurable_transport hm n).sub
        ((hA n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      (he n) t g L hg hb
  · simpa using (hB.const_mul C).mul_const |L|

/-- Initial mean and successive corrections.
Express both terms of each correction over the same past. -/
def corrections (A : ℕ → (ℕ → ι) → ℝ → ℝ) (N : ℕ) : ℕ → (ℕ → ι) → ℝ → ℝ
  | 0 => A N
  | j+1 => fun y s => A (N+j+1) y s - V.movePast (A (N+j)) y s

/-- Telescoping observations.
One more return moves the preceding mean to the new plaque
without changing its observation. The initial index is arbitrary. -/
theorem corrections_limit (N : ℕ) (hA : ∀ n, Measurable (uncurry (A n)))
    (hI : ∀ n, Integrable (uncurry (A n)) (V.E.m.snd.prod volume))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L)
    (hl : Tendsto (fun n => V.pastObservation (A n) t g) atTop (𝓝 R)) :
    ∃ m : ℕ → ℝ, V.pastObservation (V.corrections A N 0) t g = m 0 ∧
      (∀ j, V.pastObservation (V.corrections A N (j+1)) t g = m (j+1) - m j) ∧
      Tendsto m atTop (𝓝 R) := by
  refine ⟨fun j => V.pastObservation (A (N+j)) t g,rfl,?_,
    hl.comp (tendsto_atTop_mono (f := id) (fun j => Nat.le_add_left j N) tendsto_id)⟩
  intro j
  have hi : Integrable (uncurry (V.corrections A N (j+1))) (V.E.m.snd.prod volume) :=
    (hI (N+j+1)).sub (V.move_integrable (hI (N+j)))
  simp only [← Nat.add_assoc]
  rw [← V.joint_past hi t hg hb,← V.past_return (hA (N+j)) (hI (N+j)) t hg hb,
    ← V.joint_past (hI (N+j+1)) t hg hb,
    ← V.joint_past (V.move_integrable (hI (N+j))) t hg hb]
  exact V.joint_sub (V.lift_integrable (hI (N+j+1)))
    (V.lift_integrable (V.move_integrable (hI (N+j)))) t hg hb

end
end Flows.Framework.YoungStructure.Realization
