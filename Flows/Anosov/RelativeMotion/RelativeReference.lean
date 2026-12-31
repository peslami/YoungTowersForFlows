module

public import Flows.Anosov.RelativeMotion.RelativeStep

/-! # Reference point of the volume change -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {V : Volume M}
    {s : Finset (Box A)} {U : Box A} {I J : Set ℝ} {l : ℝ → ℝ → ℝ}
    {x y z r D B θ q : ℝ}

/-- Shifted coordinate product.
Compare the product of derivatives to the Jacobian at a bounded time shift. -/
theorem shifted_product (s : Finset (Box A)) (hn : s.Nonempty)
    (h : Reference A V) (T : ℝ) :
    ∃ L > 0, ∀ r : ℝ, ∀ U : Box A, ∀ n (R : Slice U n r) (S : Itinerary A n),
      R.Tracks s S → ∀ x ∈ R.I, ∀ y ∈ R.J, ∀ t : ℝ, |t| ≤ T → ∀ i ≤ n,
      |deriv (coord S.f i) x * deriv (coord S.g i) y| ≤
        L * h.jac i (A.act t (disk U.b (x,y))) := by
  obtain ⟨_,L,_,hL,hj⟩ := h.iterated s hn
  obtain ⟨K,hK,hk⟩ := h.shift_jac T
  refine ⟨L*K,mul_pos hL hK,?_⟩
  rintro r U n R S ⟨hW,hw,_,_,hp⟩ x hx y hy t ht i hi
  obtain ⟨hf,he⟩ := (hp x hx y hy).2.2
  obtain ⟨j,hj',_,hb⟩ := hj n S hw _ hf i hi
  rw [hW,he,← h.jac_eq hj'] at hb
  rw [mul_assoc]
  exact hb.2.trans (mul_le_mul_of_nonneg_left (hk _ ht i _) hL.le)

/-- Relaxation of the rate.
Use a larger geometric rate without changing the limiting derivative. -/
theorem Limit.slower (h : Limit s U I J y r D B θ l)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hq : θ ≤ q) : Limit s U I J y r D B q l := by
  refine ⟨h.uniform,h.continuous,h.unit,h.range,?_⟩
  intro x hx n R S hS hx' hJ i hi z hz
  obtain ⟨ha,hb⟩ := h.finite x hx n R S hS hx' hJ i hi z hz
  exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ hq i) hB)⟩

/-- For Lemma 13.2. One-flight bounds.
Use both the terminal ratio and the limiting ratio for the subtracted term. -/
def OneFlight {n : ℕ} (S : Itinerary A n) (i : ℕ) (x y z a K q j : ℝ) :=
  |term S i x z| ≤ K*j ∧
  |term S i x z - rho S.g n y z * term S i x y| ≤ K*q^i*j ∧
  |term S i x z - a * term S i x y| ≤ K*q^i*j

end Flows.Anosov.Relative
