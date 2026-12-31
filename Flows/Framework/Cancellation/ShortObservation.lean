module

public import Flows.Framework.Cancellation.ShortLine

/-! # Stable observations after inverse returns -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
variable {v : X → ℝ → ℝ} {g : M → ℝ} {γ C r : ℝ}

/-- Stable origin after inverse returns.
On the invariant set of pasts the preceding time takes the
earlier stable origin to the present one. -/
theorem preceding_return (n : ℕ) (p : X × (ℕ → ι)) (hp : p.2 ∈ V.good) :
    ψ.act (preceding (T := T) n p)
      (T.b (((backward T.B)^[n] p).1,V.π ((backward T.B)^[n] p).2)) =
    T.b (p.1,V.π p.2) := by
  induction n generalizing p with
  | zero => simp [preceding,elapsed,ψ.zero]
  | succ n ih =>
    have h := T.returnS (p.2 0) _ (T.strips.inside _ p.1) (V.π (tail p.2))
    rw [T.strips.right,← V.code _ hp] at h
    have he := ih (backward T.B p) (V.invariant hp)
    unfold preceding at he ⊢
    rw [elapsed,iterate_succ_apply,ψ.add,he]
    exact h

/-- Transported observation integrand.
The inverse return changes only the input profile. The test
is evaluated at the present stable origin. -/
def shortPair (v : X → ℝ → ℝ) (n : ℕ) (t : ℝ) (g : M → ℝ)
    (z : (X × (ℕ → ι)) × ℝ) :=
  v (stableReturn T n z).1.1 (stableReturn T n z).2 *
    g (ψ.act (t+z.2) (T.b (z.1.1,V.π z.1.2)))

/-- Transport of the observation time.
The extra height in the input equals the preceding stable time,
so the flow law restores the present origin at every signed time. -/
theorem short_pair_eq (v : X → ℝ → ℝ) (n : ℕ) (t : ℝ) (g : M → ℝ) :
    stablePair T v (V.π ∘ Prod.snd) t g ∘ stableReturn T n =ᵐ[V.E.m.prod volume]
      V.shortPair v n t g := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (hs.quasiMeasurePreserving.ae V.full)] with z hz
  simp only [comp_apply,stablePair,shortPair,stableReturn]
  rw [← add_assoc,ψ.add,V.preceding_return n z.1 hz]

/-- Stable observation on the product measure.
Use invariance of the joint measure times Lebesgue measure
to obtain both absolute integrability and the integral formula. -/
theorem short_observation (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    (n : ℕ) (t : ℝ) :
    Integrable (V.shortPair v n t g) (V.E.m.prod volume) ∧
    V.stableObservation v t g = ∫ z, V.shortPair v n t g z ∂V.E.m.prod volume := by
  let _ := T.phase_borel
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hb (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  have hi := V.stable_pair_integrable hv.integrable (V.measurable.comp measurable_snd) t
    (hg.control.continuous zero_lt_one).measurable hb
  have hp := V.stableReturn_preserves n
  have he := integral_map hp.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hp.map_eq.le)
  rw [hp.map_eq] at he
  have h := V.short_pair_eq v n t g
  exact ⟨(hp.integrable_comp_of_integrable hi).congr h,
    (integral_prod _ hi).symm.trans (he.trans (integral_congr_ae h))⟩

/-- Stable observation in height coordinates.
Integrate first in height at each fixed future and symbolic past. -/
theorem short_observation_iterated (hv : EntryEstimates T v γ C r) (hg : UnitLip g)
    (n : ℕ) (t : ℝ) :
    V.stableObservation v t g = ∫ p, ∫ s,
      v ((backward T.B)^[n] p).1 (s + preceding (T := T) n p) *
        g (ψ.act (t+s) (T.b (p.1,V.π p.2))) ∂volume ∂V.E.m := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨hi,he⟩ := V.short_observation hv hg n t
  exact he.trans (integral_prod _ hi)

end
end Flows.Framework.YoungStructure.Realization
