module

public import Flows.Framework.Profiles.CenteredObservation

/-! # Uniform estimates for the output windows -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}

omit [MeasurableSpace Y] in
/-- Common output bounds.
The first shift of support comes from smoothing, the second
from translating the smoothed profile. -/
theorem output_bounds (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K) (hq : 0 ≤ Q) (i : ℕ) :
    (∀ x s, R+2 ≤ |s| → (u.output Q i).value x s = 0) ∧
    ∀ x, HeightBound ((u.output Q i).value x) (4*K) := by
  obtain ⟨hr,hl,he⟩ := width_bounds hq i
  let w := u.average (dyadicWidth Q i) hr
  have ht (x s) (h : R+1 ≤ |s|) : w.value x s = 0 :=
    average_support (hs x) (dyadicWidth Q i) s (by linarith)
  have hv (x) : HeightBound (w.value x) K := (hu x).average (u.slice x) hr
  by_cases hi : i = 0
  · rw [output,ite_eq_left hi]
    exact ⟨fun x s h => ht x s (by linarith),fun x => (hv x).mono (by linarith [(hv x).1])⟩
  rw [output,ite_eq_right hi]
  constructor
  · intro x s h
    have hz := quarter_support ht (-dyadicWidth Q i) x s (by
      rw [abs_neg,abs_of_pos hr]; linarith)
    exact mul_eq_zero_of_right 4 hz
  intro x
  exact ((hv x).quarter (w.slice x) (-dyadicWidth Q i)).scale (a := 4) (by norm_num)

/-- Observation of an output.
The bound is independent of the index and the smoothing scale. -/
theorem observe_output_bound (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (t : ℝ) (hg : Measurable g) (hb : ∀ p, |g p| ≤ L)
    (hk : 0 < K) (hr : 1 ≤ R) (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K) (hq : 0 ≤ Q) (i : ℕ) :
    |(u.output Q i).observe ψ o ν t g| ≤ (1+2*(R+2))*(4*K)*|L| := by
  obtain ⟨ht,hv⟩ := output_bounds hs hu hq i
  exact ((u.output Q i).observation_bound ψ ho hn t hg hb (by positivity : 0 < 4*K)
    (by linarith : 1 ≤ R+2) ht hv).2

variable [MetricSpace X]

/-- Uniform centered bound.
The reference profile is fixed before the choice of unit amplitude,
scale, observation time and bounded test. -/
theorem centered_bound (w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ (i : ℕ) (u : Profile X Y) (γ : ℝ),
      u.Amplitude γ 1 → ∀ (t L : ℝ) (g : M → ℝ), Measurable g → (∀ p, |g p| ≤ L) →
      |u.centered w ψ o ν Q i t g| ≤ C*|L| := by
  obtain ⟨R,K,hr,hk,hs,hw⟩ := w.bounded
  have hp := zero_lt_one.trans_le hr
  refine ⟨28+3*((1+2*(R+2))*(4*K)),by positivity,fun Q hq i u γ hu t L g hg hb => ?_⟩
  have he := observe_output_bound ψ ho hn t hg hb one_pos le_rfl hu.1 hu.height hq i
  have hf := observe_output_bound ψ ho hn t hg hb hk hr hs hw hq 0
  have hm : |u.mass ν| ≤ 3 := by
    have ha := (u.observation_bound ψ ho hn t (measurable_const (a := (1:ℝ)))
      (fun _ => (show |(1:ℝ)| ≤ 1 by norm_num)) one_pos le_rfl hu.1 hu.height).2
    norm_num [observe,mass] at ha
    exact ha
  unfold centered
  refine (abs_sub _ _).trans ((add_le_add he (show _ ≤ 3*((1+2*(R+2))*(4*K)*|L|) from ?_)).trans ?_)
  · split
    · rw [abs_mul]
      exact mul_le_mul hm hf (abs_nonneg _) (by norm_num)
    rw [abs_zero]
    positivity
  linarith

end Profile
end
end Flows.Framework
