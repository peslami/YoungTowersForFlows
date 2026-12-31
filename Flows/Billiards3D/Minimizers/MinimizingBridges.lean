import Flows.Billiards3D.Minimizers.PhysicalFlights

/-! # Arbitrary-depth minimizing bridges

The objective is the full sum of lengths over the finite interval. Competitors
are constrained only by the closed balls of the spliced word and the two
fixed endpoints. No contact, direction or visibility test is imposed on them.

The single-vertex comparison below adapts the argument of
Flows.Billiards3D.Exchange.Polygon, theorem finite (Apache 2.0).
-/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {l r i : ℤ} {n : ℕ}

/-- Attainment and minimality, with both endpoints fixed. -/
def Minimizes (n : ℕ) (w u : Orbit T) (x : Positions) : Prop :=
  let S := bridge T (splice w u) (-n) n (w.q (-n)) (u.q n)
  x ∈ S ∧ IsMinOn (total (-n) n) S x

theorem minimizer_exists (hn : 1 ≤ n) (hc : w.ball 0 = u.ball 0) :
    ∃ x, Minimizes n w u x := by
  have ha : w.q (-n) ∈ zone T (splice w u (-n)) := by
    rw [splice_left _ _ (by omega : -(n:ℤ) ≤ 0)]
    exact on_ball _ _
  have hz : u.q n ∈ zone T (splice w u n) := by
    rw [splice_right hc (by omega : 0 ≤ (n:ℤ))]
    exact on_ball _ _
  exact (compact_bridge T (splice w u) (-n) n (w.q (-n)) (u.q n)).exists_isMinOn
    (bridge_nonempty (by omega : -(n:ℤ) < n) ha hz) (continuous_total _ _).continuousOn

theorem Minimizes.join (hx : Minimizes n w u x) (hn : 1 ≤ n)
    (hc : w.ball 0 = u.ball 0) : Joined (some n) w u x := by
  obtain ⟨h,hm⟩ := hx
  refine ⟨by intro m he; cases he; omega,hc,h.1,?_,?_⟩
  · intro j hj y hy
    have hi := hj n rfl
    have hy' : Function.update x j y ∈
        bridge T (splice w u) (-n) n (w.q (-n)) (u.q n) := by
      refine ⟨?_,?_,?_⟩
      · intro k
        by_cases hk : k = j
        · simpa only [hk,Function.update_self] using hy
        rw [Function.update_of_ne hk]
        exact h.1 k
      · rw [Function.update_of_ne hi.1.ne]
        exact h.2.1
      rw [Function.update_of_ne hi.2.ne']
      exact h.2.2
    have hi' : 0 ≤ total (-n) n (Function.update x j y) - total (-n) n x :=
      sub_nonneg.mpr (hm hy')
    rw [replace hi.1 hi.2] at hi'
    exact sub_nonneg.mp hi'
  intro m he
  cases he
  exact h.2

/-- Displacement in the actual orthogonal plane of the reference leg. -/
theorem LegControl.transverse_le {D m : ℝ} (h : LegControl w x i D m) :
    ‖transverse (w.v i) (x i - w.q i)‖ ≤ D := by
  obtain ⟨t,ht⟩ := h.projection
  have hu := (transverse.norm_le _ (w.v_unit i)).trans ht
  rw [transverse.sub,transverse.smul,transverse.self (w.v_unit i),smul_zero,sub_zero] at hu
  exact hu

/-- Uniform physicality, clearance and projected decay for every minimizing
bridge between the given endpoints. A single central incidence bound suffices. -/
theorem uniform_minimizers (hT : T.FiniteHorizon) {e C₀ : ℝ}
    (he : 0 < e) (hc : 0 < C₀) :
    ∃ s Q : ℝ, 0 < s ∧ 0 < Q ∧ ∀ α : ℝ, 0 < α → α ≤ s →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ n : ℕ, 1 ≤ n → ∀ w u : Orbit T, w.ball 0 = u.ball 0 → e ≤ w.cosine 0 →
    ‖w.q 0 - u.q 0‖ ≤ C₀*h → ‖w.v 0 - u.v 0‖ ≤ C₀*h →
    Guarded w (-n) 0 α (K*h) → Guarded u 0 n α (K*h) →
    (∃ x, Minimizes n w u x) ∧
    ∀ x, Minimizes n w u x →
      Physical n w u x α (K*h) ∧
      (∀ i ∈ Ico (-(n:ℤ)) 0, ‖transverse (w.v i) (x i - w.q i)‖ ≤ Q*h*scale s i ∧
        ‖velocity x i - w.v i‖ ≤ Q*h*scale s i) ∧
      (∀ i ∈ Ico 0 (n:ℤ), ‖transverse (u.v i) (x i - u.q i)‖ ≤ Q*h*scale s i ∧
        ‖velocity x i - u.v i‖ ≤ Q*h*scale s i) := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨Q,hQ,hu⟩ := uniform_join d he hc
  refine ⟨speedRate d,Q,speedRate_pos d,hQ,fun α hα hs => ?_⟩
  obtain ⟨K,hK,h₀,hp,hj⟩ := hu α hα hs
  refine ⟨K,hK,h₀,hp,fun h hh hh' n hn w u hball hw hq hv gl gr =>
    ⟨minimizer_exists hn hball,fun x hx => ?_⟩⟩
  obtain ⟨hp',hl,hr⟩ := hj h hh hh' n w u x (hx.join hn hball) hw hq hv gl gr
  exact ⟨hp',fun i hi => ⟨(hl i hi).transverse_le,(hl i hi).velocityBound⟩,
    fun i hi => ⟨(hr i hi).transverse_le,(hr i hi).velocityBound⟩⟩

end Flows.Billiards3D.Section.Polygon
end
