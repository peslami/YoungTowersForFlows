module

public import Flows.Framework.Replacement.ArrivalWindow
public import Flows.Framework.Cancellation.ShortError

/-! # Absorbing the length of the arrival window -/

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
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}
open Recovery
open Real
variable {a d P : ℝ}

/-- Exponential cost of the window.
Reserve half of the available exponent to absorb the
number of unit intervals covering the height support. -/
theorem arrival_length (ha : 0 < a) (hd : 2*a ≤ d) (hp : 0 ≤ P) (hr : 0 ≤ R) :
    ∃ N : ℕ, P+2*R < N ∧ (N:ℝ)*exp (a*P) ≤ (a⁻¹+2*R+2)*exp (d*P) := by
  let N := ⌈P+2*R+1⌉₊
  have hu : (N:ℝ) < P+2*R+1+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : P ≤ a⁻¹*exp (a*P) := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha]
    linarith [add_one_le_exp (a*P)]
  have hi := le_mul_of_one_le_right (show 0 ≤ 2*R+2 by positivity)
    (one_le_exp (mul_nonneg ha.le hp))
  refine ⟨N,lt_of_lt_of_le (lt_add_one _) (Nat.le_ceil _),?_⟩
  have hl : (N:ℝ) ≤ (a⁻¹+2*R+2)*exp (a*P) := by linarith
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right hd hp])) (by positivity)

/-- Cost of the square estimate.
The moment retained for the first past is independent
of the observation time. -/
theorem arrival_cost (hL : 0 ≤ L) (ha : 0 < a) (hd : 2*a ≤ d)
    (hp : 0 ≤ P) (hr : 0 ≤ R) (B t : ℝ) :
    ∃ N : ℕ, P+2*R < N ∧ B^2*N*(N*L*exp (-(2*a)*(t+(-R-P)))) ≤
      (exp (d*P) * (B * (sqrt L * exp (a*R) * (a⁻¹+2*R+2)) * exp (-a*t)))^2 := by
  obtain ⟨N,hN,hn⟩ := arrival_length ha hd hp hr
  refine ⟨N,hN,?_⟩
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
    (sq_nonneg (B * sqrt L * exp (a*R) * exp (-a*t)))
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  simp only [mul_pow,sq_sqrt hL,← exp_nat_mul]
  push_cast
  rw [show -(2*a)*(t+(-R-P)) = 2*(a*P) + (2*(a*R) + 2*(-a*t)) by ring,
    exp_add,exp_add]
  ring

/-- Averaging error at arrival.
Take the window at the first past before applying the
contraction estimate in the joint measure. -/
theorem arrival_error (ht : T.ExponentialTail) (hr : 0 ≤ R) :
    ∃ E a : ℝ, 0 < E ∧ 0 < a ∧ ∀ {U : X × (ℕ → ι) → ℝ → ℝ} {B : ℝ},
      Measurable (uncurry U) → Integrable (uncurry U) (V.E.m.prod volume) →
      0 ≤ B → (∀ p s, |U p s| ≤ B) →
      (∀ p s, U p s ≠ 0 → |s| ≤ V.previousTime p.2 + R ∧ s ≤ R) →
      ∀ g, UnitLip g → ∀ t : ℝ,
      |(∫ z, U z.1 z.2 * g (ψ.act (t+z.2) (T.b (z.1.1,V.π z.1.2))) ∂V.E.m.prod volume) -
        V.stableObservation (V.stableMean U) t g| ≤ B * E * exp (-a*t) := by
  obtain ⟨c,L,hc,hL,hw⟩ := V.window_rate ht
  obtain ⟨d,hd,he⟩ := ht
  obtain ⟨K,hK,hsec⟩ := V.past_section_bound
  let a := min c d / 2
  have ha : 0 < a := half_pos (lt_min hc hd)
  have hac : 2*a ≤ c := by unfold a; linarith [min_le_left c d]
  have had : 2*a ≤ d := by unfold a; linarith [min_le_right c d]
  let J := sqrt L * exp (a*R) * (a⁻¹+2*R+2)
  have hJ : 0 < J := by unfold J; positivity
  let f := fun y => exp (d*V.previousTime y)
  have hf : Integrable f V.E.m.snd := V.previous_integrable hd he
  have hI : 0 ≤ ∫ y, f y ∂V.E.m.snd := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨K*J*((∫ y, f y ∂V.E.m.snd)+1),a,by positivity,ha,?_⟩
  intro U B hm hi hB hu hs g hg t
  have hs' (p s) (h : U p s ≠ 0) : -R-V.previousTime p.2 ≤ s ∧ s ≤ R := by
    obtain ⟨h₁,h₂⟩ := hs p s h
    exact ⟨by linarith [(abs_le.mp h₁).1],h₂⟩
  obtain ⟨hj,hh⟩ := V.arrival_pairing hm hi hu (fun p =>
    ⟨-R-V.previousTime p.2,R+1,fun s h => ⟨(hs' p s h).1,(hs' p s h).2.trans_lt
      (lt_add_one _)⟩⟩) hg t
  rw [hh]
  refine (hsec hj (hf.mul_const (B*J*exp (-a*t))) ?_).trans ?_
  · intro y
    have hp : 0 ≤ V.previousTime y := T.positive.le.trans (T.lowerU _ _)
    obtain ⟨N,hN,hn⟩ := arrival_cost hL.le ha had hp hr B t
    let b := -R-V.previousTime y
    have hz (x s) (h : U (x,y) s ≠ 0) : s ∈ Ico b (b+N) := by
      refine ⟨(hs' (x,y) s h).1,?_⟩
      unfold b
      linarith [(hs' (x,y) s h).2]
    obtain ⟨hk,hl⟩ := hw (2*a) (by positivity) hac g hg (V.π y) t b N
    obtain ⟨hm',he'⟩ := V.arrival_section hm hu hg y t b N hz hk
    exact ⟨hm',he'.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hn)⟩
  have hp (y) : |f y * (B*J*exp (-a*t))| = f y * (B*J*exp (-a*t)) :=
    abs_of_nonneg (by unfold f; positivity)
  simp only [hp]
  rw [integral_mul_const]
  exact (le_add_of_nonneg_right (show 0 ≤ B*K*J*exp (-a*t) by positivity)).trans_eq (by ring)

end
end Flows.Framework.YoungStructure.Realization
