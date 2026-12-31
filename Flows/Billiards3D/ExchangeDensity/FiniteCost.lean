import Flows.Billiards3D.ExchangeDensity.SummableCost
import Flows.Billiards3D.Endpoints.EndData

/-! # Matched data in finite endpoint coordinates

Approximation here takes place at fixed depth. The loss of a factor two in
the incidence and displacement constants is independent of that depth.
-/

open Set Billiard3D Real Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {c D s α : ℝ}

/-- Incidence and displacement for the actual finite segment, including
the reflected outgoing velocity at its last point. -/
def FiniteInput (w : Orbit T) (z : Word T) (p : States) (c D s α : ℝ) (i : ℤ) : Prop :=
  w.ball i = z i ∧
  c * scale (α/2) i ≤ min (w.cosine i) (FiniteSource.cosine T p i) ∧
  w.cosine i * ‖(p i).1 - w.q i‖^2 ≤ (D * scale s i)^2 ∧
  ‖(p i).2 - w.v i‖ ≤ D * scale s i

/-- Transfer to regular approximants simultaneously on the chosen closed half. -/
theorem Approx.eventually_input {a : ℕ → Orbit T} {z : Word T} {n : ℕ} {p : States}
    {w : Orbit T} {l r : ℤ} (h : Approx a z n p) (hc : 0 < c) (hD : 0 < D)
    (hl : -(n:ℤ) ≤ l) (hr : r ≤ n)
    (hp : ∀ i ∈ Icc l r, FiniteInput w z p c D s α i) :
    ∀ᶠ j in atTop, ∀ i ∈ Icc l r, CostInput w (a j) (c/2) (2*D) s α i := by
  refine (eventually_all_finite (Set.finite_Icc l r)).mpr ?_
  intro i hi
  have h₀ : Inside (some n) i := by
    intro m hm
    cases hm
    exact ⟨hl.trans hi.1,hi.2.trans hr⟩
  obtain ⟨he,hcos,hq,hv⟩ := hp i hi
  have hc' := mul_lt_mul_of_pos_right (half_lt_self hc) (scale_pos (α/2) i)
  have hD' := mul_lt_mul_of_pos_right (show D < 2*D by linarith) (scale_pos s i)
  have hq' : w.cosine i * ‖(p i).1 - w.q i‖^2 < (2*D * scale s i)^2 :=
    hq.trans_lt (pow_lt_pow_left₀ hD' (mul_pos hD (scale_pos _ _)).le (by decide))
  have u := (h.cosine h₀).eventually_const_lt
    (hc'.trans_le (hcos.trans (min_le_right _ _)))
  have v := ((h.state i h₀).snd_nhds.sub (tendsto_const_nhds (x := w.v i))).norm
  have t := (tendsto_const_nhds (x := w.cosine i)).mul
    (((h.state i h₀).fst_nhds.sub (tendsto_const_nhds (x := w.q i))).norm.pow 2)
  filter_upwards [u,t.eventually_lt_const hq',v.eventually_lt_const (hv.trans_lt hD')]
    with j hj hk hm
  exact ⟨he.trans (h.same j i h₀).symm,
    le_min (hc'.le.trans (hcos.trans (min_le_left _ _))) hj.le,hk.le,hm.le⟩

end Flows.Billiards3D.Section.Polygon
end
