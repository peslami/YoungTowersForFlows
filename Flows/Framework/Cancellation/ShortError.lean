module

public import Flows.Framework.Cancellation.ShortWindow
public import Flows.Framework.Cancellation.ShortMoment

/-! # Observation error after the stable transfer -/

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
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
variable {r A : ℝ}

/-- Window centered at the preceding time.
Separate the preceding time from the observation time before
integrating over the first past. -/
theorem short_window_factor (hL : 0 ≤ L) (N : ℕ) (R s t : ℝ) :
    C^2 * (N*L*Real.exp (-(2*a)*(t+(-R-s)))) =
      (Real.exp (a*s) * (C*Real.sqrt (N*L)*Real.exp (a*R)*Real.exp (-a*t)))^2 := by
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [← Real.exp_nat_mul]
  push_cast
  rw [show -(2*a)*(t+(-R-s)) = 2*(a*s)+(2*(a*R)+2*(-a*t)) by ring,
    Real.exp_add,Real.exp_add]
  ring

/-- Observation comparison for stable transfer.
For each first past center the window at the preceding time
of one fixed future. Use a common exponent for the window
estimate and the past moment. -/
theorem short_error (ht : T.ExponentialTail) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q →
      ∀ {v : X → ℝ → ℝ} {γ r : ℝ}, EntryEstimates T v γ C r →
      ∀ g, UnitLip g → ∀ t : ℝ,
      |V.stableObservation v t g - V.stableObservation (V.stableTransfer n v) t g| ≤
        B*Real.exp (B*q-a*t) := by
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero (show T.ν univ ≠ 0 by simp [T.mass])
  obtain ⟨c,L,hc₀,hL,hw⟩ := V.window_rate ht
  obtain ⟨a,P,J,ha,ha',hP,hJ,hm⟩ := V.short_moment ht hc₀
  obtain ⟨K,hK,hsec⟩ := V.past_section_bound
  let R := C+2*T.C
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R)
  let E := C*Real.sqrt (N*L)*Real.exp (a*R)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨B,hB,hcost⟩ := short_moment_cost ha hP hd (show 0 ≤ K*J*E by positivity)
  refine ⟨B,a,hB,ha,?_⟩
  intro q hq n hn v γ r hv g hg t
  obtain ⟨hi,he⟩ := V.short_pairing hv hg n t
  obtain ⟨hb,hu⟩ := hm n x₀ (E*Real.exp (-a*t)) (by positivity)
  rw [he]
  refine (hsec hi hb ?_).trans ((mul_le_mul_of_nonneg_left hu hK.le).trans
    (le_trans (le_of_eq ?_) (hcost q hq n hn t)))
  · intro y
    obtain ⟨hj,hk⟩ := hw (2*a) (by positivity) ha' g hg (V.π y) t
      (-R-preceding (T := T) n (x₀,y)) N
    obtain ⟨hf,hf'⟩ := V.short_section hv hg hN.le n x₀ y t hj
    exact ⟨hf,hf'.trans ((mul_le_mul_of_nonneg_left hk (sq_nonneg C)).trans_eq
      (short_window_factor hL.le N R _ t))⟩
  · ring

end
end Flows.Framework.YoungStructure.Realization
