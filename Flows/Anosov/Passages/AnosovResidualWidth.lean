module

public import Flows.Anosov.RelativeMotion.RelativeTrackedJac
public import Flows.Anosov.Passages.PassageWidth

/-! # The stable derivative at a prescribed terminal width -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {V : Volume M}

/-- For Lemma 11.6. Stable derivative and spatial Jacobian.
Allow any reference point in the tracked rectangle and a bounded shift of its time origin. -/
theorem Parameters.stable_width (P : Parameters A) (h : Reference A V) {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ U : Box A, ∀ n (R : Slice U n P.r) (S : Itinerary A n),
      R.Tracks P.s S → ∀ u v : ℝ, u < v → Icc u v ⊆ R.I →
      |coord S.f n v - coord S.f n u| ∈ Icc a b →
      ∀ x ∈ R.I, ∀ y ∈ R.J, ∀ z ∈ R.J, ∀ t : ℝ, |t| ≤ T →
      let J := h.jac n (A.act t (disk U.b (x,y)))
      |deriv (coord S.g n) z| ∈ Icc (c * ((v-u)*J)) (C * ((v-u)*J)) := by
  obtain ⟨l,L,hl,hL,hj⟩ := h.iterated P.s P.nonempty
  obtain ⟨K,hK,hk⟩ := P.tracked_jac h T
  refine ⟨l/K/(exp P.osc*b),exp P.osc*(L*K)/a,by positivity,by positivity,?_⟩
  intro U n R S hS u v huv hi hw x hx y hy z hz t ht J
  have h₀ : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact (abs_nonneg _).trans ht
  have h₁ := hk U n R S hS x hx x hx y hy z hz t ht 0 h₀ n le_rfl
  have h₂ := hk U n R S hS x hx x hx z hz y hy 0 h₀ t ht n le_rfl
  rw [A.zero] at h₁ h₂
  refine Passage.stable_width (P.regular hS).1 huv hi hx (P.distortion hS le_rfl) ha hb hw ?_
  obtain ⟨hW,hm,_,_,hr⟩ := hS
  obtain ⟨hf,hx'⟩ := (hr x hx z hz).2.2
  obtain ⟨j,hj',_,hp⟩ := hj n S hm _ hf n le_rfl
  rw [hW,hx',← h.jac_eq hj'] at hp
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    exact (mul_le_mul_of_nonneg_left h₁ hl.le).trans
      ((show l * (K * h.jac n (disk U.b (x,z))) = l * h.jac n (disk U.b (x,z)) * K by
        ring).trans_le (mul_le_mul_of_nonneg_right hp.1 hK.le))
  rw [mul_assoc]
  exact hp.2.trans (mul_le_mul_of_nonneg_left h₂ hL.le)

end Flows.Anosov.Relative
