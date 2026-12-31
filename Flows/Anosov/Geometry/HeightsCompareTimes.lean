module

public import Flows.Anosov.Geometry.HeightsLower
public import Flows.Anosov.Geometry.HeightsBalance
public import Flows.Anosov.Geometry.HeightsChart

/-! # Comparison of two elapsed times -/

@[expose] public section
open Real
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Time comparison in either direction.
Use the lower displacement bound and balance separation with contraction. -/
theorem compare_times :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ {s t u c C K d : ℝ} {p q x y : M}, |s| = 1 → |t-u| < r →
        0 < c → 0 ≤ C → 0 ≤ K → 0 ≤ d → d ≤ 1 →
        dist p q ≤ C*d → dist (A.act t x) (A.act t y) ≤ C*d →
        (∀ n : ℕ, dist (A.act (n*s) p) (A.act (n*s) (A.act t x)) ≤ K * exp (-c*n)) →
        (∀ n : ℕ, dist (A.act (n*s) q) (A.act (n*s) (A.act u y)) ≤ K * exp (-c*n)) →
        |t-u| ≤ ((2*C+2*K*exp c)/r) * d ^ (c/(c+L)) := by
  obtain ⟨r,hr,h⟩ := lower A
  obtain ⟨L,hL,g⟩ := growth A
  refine ⟨r,L,hr,hL,?_⟩
  intro s t u c C K d p q x y hs ht hc hC hK hd hd' h₀ h₁ hx hy
  apply comparison hc hL hr hC hK hd hd'
  intro n
  let f := A.act (n*s)
  have hl := h (f (A.act u y)) (t-u) ht
  have he : A.act (t-u) (f (A.act u y)) = f (A.act t y) := by
    unfold f
    rw [A.add,add_comm (t-u),← A.add,A.add (t-u),sub_add_cancel]
  rw [he] at hl
  have hg {a b : M} (hab : dist a b ≤ C*d) :
      dist (f b) (f a) ≤ exp (L*n) * (C*d) :=
    (dist_comm _ _).trans_le ((g s hs n a b).trans
      (mul_le_mul_of_nonneg_left hab (exp_pos _).le))
  refine hl.trans ((dist_triangle _ (f (A.act t x)) _).trans ?_)
  refine (add_le_add (hg h₁) ((dist_triangle _ (f p) _).trans
    (add_le_add ((dist_comm _ _).trans_le (hx n))
      ((dist_triangle _ (f q) _).trans (add_le_add
        (hg ((dist_comm _ _).trans_le h₀)) (hy n)))))).trans_eq ?_
  ring

end Flows.Anosov.Flow.Heights
