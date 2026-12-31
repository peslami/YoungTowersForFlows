module

public import Flows.Anosov.RelativeMotion.RelativeAtReference

/-! # Spatial Jacobians along a tracked rectangle -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n i : ℕ} {S : Itinerary A n} {V : Volume M}

/-- Distortion of the product.
Compare both signed coordinate derivatives in absolute value. -/
theorem Parameters.product_distortion (P : Parameters A) {R : Slice U n P.r}
    (hS : R.Tracks P.s S) (hi : i ≤ n) {x u y z : ℝ}
    (hx : x ∈ R.I) (hu : u ∈ R.I) (hy : y ∈ R.J) (hz : z ∈ R.J) :
    |deriv (coord S.f i) x * deriv (coord S.g i) y| ≤
      (exp P.osc)^2 * |deriv (coord S.f i) u * deriv (coord S.g i) z| := by
  obtain ⟨hf,hg⟩ := P.regular hS
  have hw := P.widths U n R S hS
  have hs := (Passage.distortion hf hg P.rate P.length
    (fun _ hk => (hw _ hk.le).1) (fun _ hk => (hw _ hk.le).2) hi).2
  have h₁ := ratio (hf.derivative hi hx).2.1 (hf.derivative hi hu).2.1
    (le_of_abs_le (P.distortion hS hi x hx u hu))
  have h₂ : |deriv (coord S.g i) y| ≤ exp P.osc * |deriv (coord S.g i) z| :=
    ratio (hg.derivative hi hy).2.1 (hg.derivative hi hz).2.1 (le_of_abs_le (hs y hy z hz))
  rw [abs_mul,abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Tracked spatial Jacobians.
Allow bounded shifts of both time origins. -/
theorem Parameters.tracked_jac (P : Parameters A) (h : Reference A V) (T : ℝ) :
    ∃ C > 0, ∀ U : Box A, ∀ n (R : Slice U n P.r) (S : Itinerary A n),
      R.Tracks P.s S → ∀ x ∈ R.I, ∀ u ∈ R.I, ∀ y ∈ R.J, ∀ z ∈ R.J,
      ∀ s : ℝ, |s| ≤ T → ∀ t : ℝ, |t| ≤ T → ∀ i ≤ n,
        h.jac i (A.act s (disk U.b (x,y))) ≤ C * h.jac i (A.act t (disk U.b (u,z))) := by
  obtain ⟨l,_,hl,_,hj⟩ := h.iterated P.s P.nonempty
  obtain ⟨K,hK,hk⟩ := h.shift_jac T
  obtain ⟨L,hL,hp⟩ := shifted_product P.s P.nonempty h T
  refine ⟨K * l⁻¹ * (exp P.osc)^2 * L,by positivity,?_⟩
  intro U n R S hS x hx u hu y hy z hz s hs t ht i hi
  have h₁ := P.product_distortion hS hi hx hu hy hz
  have h₂ := hp _ U n R S hS u hu z hz t ht i hi
  have h₃ := hk (-s) (by rwa [abs_neg]) i (A.act s (disk U.b (x,y)))
  rw [A.add,neg_add_cancel,A.zero] at h₃
  obtain ⟨hW,hw,_,_,hr⟩ := hS
  obtain ⟨hf,he⟩ := (hr x hx y hy).2.2
  obtain ⟨j,hj',_,hb⟩ := hj n S hw _ hf i hi
  rw [hW,he,← h.jac_eq hj'] at hb
  have h₄ := (le_inv_mul_iff₀ hl).mpr
    (hb.1.trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))))
  exact h₃.trans ((mul_le_mul_of_nonneg_left h₄ hK.le).trans_eq (by ring))

end Flows.Anosov.Relative
