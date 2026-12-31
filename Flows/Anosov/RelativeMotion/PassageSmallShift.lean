module

public import Flows.Anosov.Visits.PassageCocycle

/-! # Jacobians for short displacements -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {t : ℝ} {p : M}

/-- Shift within one box.
Keep the transverse labels fixed while shifting in time. -/
theorem Box.small_shift (U : Box A) (hp : p ∈ U.core) (ht : |t| ≤ U.r) :
    p ∈ U.outerBox ∧ A.act t p ∈ U.outerBox ∧
    ∀ᶠ w in 𝓝 (U.b p), (flight A U.b U.b t w).1 = w.1 := by
  let F : Coordinates → Coordinates := fun z => (z.1,t+z.2)
  have hb : dist (U.b p) 0 < U.r := hp.2
  have he : F (U.b p) ∈ closedBall 0 (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    rw [Prod.dist_eq] at hb
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
    change dist (U.b p).2 (0:ℝ) < _ at h₂
    rw [Real.dist_eq,sub_zero] at h₂
    refine max_le (h₁.le.trans (by linarith [U.pos])) ?_
    change dist (t+(U.b p).2) (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero]
    exact (abs_add_le _ _).trans (by linarith)
  have hu : A.act t p = U.b.symm (F (U.b p)) := by
    have hh := U.at_height hp.1 (s := t+(U.b p).2) (U.outer he)
    rw [add_sub_cancel_right] at hh
    exact hh
  refine ⟨⟨hp.1,hb.le.trans (show U.r ≤ 2*U.r by linarith [U.pos])⟩,?_,?_⟩
  · rw [hu]
    exact ⟨U.b.map_target (U.outer he),by
      change U.b (U.b.symm (F (U.b p))) ∈ closedBall 0 (2*U.r)
      rwa [U.b.right_inv (U.outer he)]⟩
  have hc : Continuous F := continuous_fst.prodMk (continuous_const.add continuous_snd)
  filter_upwards [U.b.open_target.mem_nhds (U.b.map_source hp.1),
    hc.continuousAt (U.b.open_target.mem_nhds (U.outer he))] with w hw hw'
  have hh : A.act t (U.b.symm w) = U.b.symm (F w) := by
    rw [U.adapted.2.2.2.1 w.1 w.2 hw,U.adapted.2.2.2.1 (F w).1 (F w).2 hw',A.add]
  change (U.b (A.act t (U.b.symm w))).1 = w.1
  rw [hh,U.b.right_inv hw']

/-- Uniform short-time bound.
Choose a common time scale over the finite cover. -/
theorem Reference.short_jac (h : Reference A V) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ t : ℝ, |t| ≤ δ → ∀ p : M, h.jac t p ≤ K := by
  obtain ⟨s,hc,_⟩ := Box.atlas A
  let := A.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨U,hU,_⟩ := hc x
  have hn : s.Nonempty := ⟨U,hU⟩
  obtain ⟨l,L,hl,hL,hj⟩ := h.jacobian s hn
  obtain ⟨W,_,hw⟩ := Finset.exists_min_image s (fun U => U.r) hn
  refine ⟨W.r,l⁻¹,W.pos,inv_pos.mpr hl,?_⟩
  intro t ht p
  obtain ⟨U,hu,hp⟩ := hc p
  obtain ⟨h₁,h₂,he⟩ := U.small_shift hp (ht.trans (hw U hu))
  have hb := (hj U hu U hu t _ p h₁ h₂ (h.jac_spec t p) id id
    differentiableAt_id differentiableAt_id he).1
  simp only [deriv_id,mul_one,abs_one] at hb
  rw [← one_div,le_div_iff₀ hl,mul_comm]
  exact hb

end Flows.Anosov.Passage
