import Flows.Billiards3D.Visits.VisitDeficit

/-! # Uniform lower bounds on visits, Lemma 20.6(ii) -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {g h : X → ℝ} {a b : ℝ} {m : ℕ}
open Real Filter
variable {ψ : X → ℝ} {μ : Measure X}

/-- Choose the common delay after the test and before
any choice of starting measure or number of observations. -/
theorem lower [IsFiniteMeasure μ] (hμ : μ univ = 1)
    (hu : ∀ ν ∈ U, ν univ = 1)
    (hrep : ∀ (g : X → ℝ) (a : ℝ), Bound U g a → (∫ x, g x ∂μ) ≤ a)
    (hF : Measurable F) (hi : ∀ A, MeasurableSet A → μ (F ⁻¹' A) = μ A)
    (hψ : Measurable ψ) (hb : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (hp : 0 < ∫ x, ψ x ∂μ)
    (hg : ∀ᶠ m : ℕ in atTop, Step U F (fun x => exp (-ψ x)) m 1)
    (hr : ∀ᶠ m : ℕ in atTop, ∀ ν ∈ U, ν.map F^[m] ∈ U)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ ν ∈ U,
      (∫ x, exp (-ψ (F^[m] x)) ∂ν) ≤ (∫ x, exp (-ψ x) ∂μ) + ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      μ {x | (∑ j ∈ Finset.range n, ψ (F^[j] x)) < fraction*n*(∫ y, ψ y ∂μ)} ≤
        ENNReal.ofReal (C * exp (-c*n)) := by
  let t := 2*fraction*(∫ x, ψ x ∂μ)
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) fraction_pos) hp
  obtain ⟨m,hs,hm,he,hm'⟩ := (hg.and (hr.and ((hd (2*t) (by positivity)).and
    (eventually_gt_atTop 0)))).exists
  have h1 (ν : Measure X) (hn : ν ∈ U) :
      (∫ x, exp (-ψ (F^[m] x)) ∂ν) ≤ exp (-2*t) := by
    refine (he _ hn).trans (le_trans ?_ (add_one_le_exp _))
    unfold t
    linarith [deficit hμ hψ hb]
  have h2 (p : ℕ) : (∫ x, exp (-series F ψ m p x) ∂μ) ≤ exp (-2*t*p) :=
    hrep _ _ (moment hF hu hs hm h1 p)
  refine ⟨(m+m:ℕ)*exp t,t/(m+m:ℕ),by positivity,by positivity,?_⟩
  intro n
  rw [show fraction*n*(∫ y, ψ y ∂μ) = t/2*n by unfold t; ring]
  exact visits hμ hF hi hψ (fun x => (hb x).1) hm' ht h2 n

end Flows.Billiards3D.Visits
