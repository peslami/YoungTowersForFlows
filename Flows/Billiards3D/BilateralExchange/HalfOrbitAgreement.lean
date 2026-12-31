import Flows.Billiards3D.ExchangeDensity.RatioLimit

/-! # Exponential agreement on both half orbits
The comparison is in the original lift. Both estimates hold at zero.
No regularity of any family of disks is needed. -/

open Set Billiard3D Real Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {c D s α : ℝ}

/-- The junction approaches its past and future suppliers at rate r. -/
def Links (w u : Orbit T) (p : States) (B r : ℝ) : Prop :=
  (∀ i : ℤ, i ≤ 0 → ‖(p i).1 - w.q i‖ ≤ B * scale r i ∧
                     ‖(p i).2 - w.v i‖ ≤ B * scale r i) ∧
  (∀ i : ℤ, 0 ≤ i → ‖(p i).1 - u.q i‖ ≤ B * scale r i ∧
                     ‖(p i).2 - u.v i‖ ≤ B * scale r i)

/-- Removing the incidence weight costs one quarter of the margin exponent. -/
theorem FiniteInput.link {z : Word T} {p : States} {i : ℤ}
    (h : FiniteInput w z p c D s α i) (hc : 0 < c) (hD : 0 < D) (ha : 0 < α) :
    ‖(p i).1 - w.q i‖ ≤ (D / √c + D) * scale (s-α/4) i ∧
    ‖(p i).2 - w.v i‖ ≤ (D / √c + D) * scale (s-α/4) i := by
  obtain ⟨_,hc₁,hp,hv⟩ := h
  let g := √c * scale (α/4) i
  have hr := sqrt_pos.mpr hc
  have hg : 0 < g := mul_pos hr (scale_pos _ _)
  have hsq : g^2 = c * scale (α/2) i := by
    unfold g scale
    rw [mul_pow, sq_sqrt hc.le, sq, ← exp_add]
    congr 2
    ring
  rw [← hsq] at hc₁
  have hgw := hc₁.trans (min_le_left _ _)
  have hs := scale_pos s i
  have ht := scale_pos (s-α/4) i
  have hq : g * ‖(p i).1 - w.q i‖ ≤ D * scale s i := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hgw (sq_nonneg _)).trans hp
  have hmul : scale (α/4) i * scale (s-α/4) i = scale s i := by
    unfold scale
    rw [← exp_add]
    congr 1
    ring
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) ht.le)
    apply (mul_le_mul_iff_right₀ hg).mp
    refine hq.trans_eq ?_
    unfold g
    rw [← hmul]
    field_simp
  · have hscale : scale s i ≤ scale (s-α/4) i := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact hv.trans (mul_le_mul (le_add_of_nonneg_left (by positivity)) hscale hs.le
      (by positivity))

/-- Every fixed index eventually lies in the prescribed closed half-window. -/
theorem links_limit {a : ℕ → States} {p : States} {N : ℕ → ℕ}
    (hc : 0 < c) (hD : 0 < D) (ha : 0 < α) (hn : Tendsto N atTop atTop)
    (hp : Tendsto a atTop (𝓝 p)) (hb : ∀ j, BothInputs w u (a j) (N j) c D s α) :
    Links w u p (D / √c + D) (s-α/4) := by
  have point (v : Orbit T) (i : ℤ)
      (h : ∀ᶠ j in atTop, FiniteInput v (splice w u) (a j) c D s α i) :
      ‖(p i).1 - v.q i‖ ≤ (D / √c + D) * scale (s-α/4) i ∧
      ‖(p i).2 - v.v i‖ ≤ (D / √c + D) * scale (s-α/4) i := by
    have ht := tendsto_pi_nhds.mp hp i
    exact ⟨le_of_tendsto (ht.fst_nhds.sub (tendsto_const_nhds (x := v.q i))).norm
      (h.mono fun _ hj => (hj.link hc hD ha).1),
      le_of_tendsto (ht.snd_nhds.sub (tendsto_const_nhds (x := v.v i))).norm
      (h.mono fun _ hj => (hj.link hc hD ha).2)⟩
  constructor
  · intro i hi
    apply point w i
    filter_upwards [hn.eventually (eventually_ge_atTop i.natAbs)] with j hj
    exact (hb j).1 i ⟨by omega,hi⟩
  · intro i hi
    apply point u i
    filter_upwards [hn.eventually (eventually_ge_atTop i.natAbs)] with j hj
    exact (hb j).2 i ⟨hi,by omega⟩

end Flows.Billiards3D.Section.Polygon
end
