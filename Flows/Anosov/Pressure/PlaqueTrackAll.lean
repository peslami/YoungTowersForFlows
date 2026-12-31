module

public import Flows.Anosov.Pressure.PlaqueBridgeSeparation
public import Flows.Anosov.Pressure.PlaqueFamilyRate
public import Flows.Anosov.Pressure.PlaqueTransitive

/-! # Tracking an arbitrary forward orbit from one prescribed arc -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Visits

/-- Tracking after a late passage.
The same neighborhood size and waiting time suffice for all targets. -/
theorem tracking_passage (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α)
    (hr : 0 < r) (hε : 0 < ρ) :
    ∃ η u b B : ℝ, 0 < η ∧ 0 ≤ u ∧ 0 ≤ b ∧ ∀ v ≥ u, ∀ D ∈ C, ∀ p : ℝ, ∀ z : M,
      (∃ x, dist p x < r/2 ∧ dist (A.act v (D.point x)) (A.act (-b) z) < η) →
      ∃ y : ℝ, dist p y ≤ r ∧ ∀ t ≥ 0,
        dist (A.act t (A.act (v+b) (D.point y))) (A.act t z) < ρ ∧
        |total A φ t (A.act (v+b) (D.point y)) - total A φ t z| ≤ B := by
  obtain ⟨η,T,B,hη,h⟩ := weighted_projection A hf hα hε
  let b := max T 0
  have hb : 0 ≤ b := le_max_right _ _
  obtain ⟨u,hu',hu''⟩ := contraction_time ha 1 (half_pos hr)
  refine ⟨η,u,b,B+4*K*b,hη,hu',hb,?_⟩
  rintro v hv D hD p z ⟨x,hx,hz⟩
  have hv₀ := hu'.trans hv
  obtain ⟨E,hE,e,he,_,hd⟩ := hc.coordinates hD v
  rw [← he] at hz
  obtain ⟨w,hw,h₁,h₂⟩ := h E (hu E hE) (e x) _ hz
  refine ⟨e.symm w,?_,?_⟩
  · have hl := D.contract 0 v hv₀ x (e.symm w)
    rw [D.initial,hd,e.apply_symm_apply,sub_zero] at hl
    have hh := hl.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv
      (neg_nonpos.mpr ha.le))) hw.le dist_nonneg (exp_pos _).le)
    exact (dist_triangle _ x _).trans (by linarith only [hx,hh,hu''])
  have hy : A.act (v+b) (D.point (e.symm w)) = A.act b (E.point w) := by
    rw [add_comm,← A.add,← he,e.apply_symm_apply]
  rw [hy]
  intro t ht'
  have h₃ := h₁ (t+b) ((le_max_left T 0).trans (le_add_of_nonneg_left ht'))
  rw [← A.add,A.add (t+b),add_neg_cancel_right] at h₃
  have h₄ := move_cost hf hα hb (h₂ t ht')
  rw [A.add b (-b),add_neg_cancel,A.zero] at h₄
  exact ⟨h₃,h₄⟩


/-- Uniform tracking from a prescribed arc.
Mix to a neighborhood of a point a fixed time before the target, and
allow that time for the stable projection to reach the required accuracy. -/
theorem track_all (ht : A.TopMixing) (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α)
    (hr : 0 < r) (hε : 0 < ρ) :
    ∃ s B : ℝ, 0 ≤ s ∧ ∀ D ∈ C, ∀ p : ℝ, ∀ z : M, ∃ y : ℝ, dist p y ≤ r ∧
      ∀ t ≥ 0, dist (A.act t (A.act s (D.point y))) (A.act t z) < ρ ∧
        |total A φ t (A.act s (D.point y)) - total A φ t z| ≤ B := by
  obtain ⟨η,u,b,B,hη,hu',hb,h⟩ := tracking_passage hu hc ha hf hα hr hε
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop u).and (uniform_passage ht (half_pos hr) hη)).exists
  refine ⟨v+b,B,add_nonneg (hu'.trans hv) hb,fun D hD p z => ?_⟩
  exact h v hv D hD p z (hv' D (hu D hD) p (A.act (-b) z))

/-- Uniform tracking from a prescribed arc.
Use a finite set of passage times to reach a neighborhood of a point a fixed time before the target, and
allow that time for the stable projection to reach the required accuracy. -/
theorem track_finite (ht : A.Transitive) (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α)
    (hr : 0 < r) (hε : 0 < ρ) :
    ∃ (S : Finset ℝ) (B : ℝ), (∀ s ∈ S, 0 ≤ s) ∧ ∀ D ∈ C, ∀ p : ℝ, ∀ z : M,
      ∃ s ∈ S, ∃ y : ℝ, dist p y ≤ r ∧
      ∀ t ≥ 0, dist (A.act t (A.act s (D.point y))) (A.act t z) < ρ ∧
        |total A φ t (A.act s (D.point y)) - total A φ t z| ≤ B := by
  classical
  obtain ⟨η,u,b,B,hη,hu',hb,h⟩ := tracking_passage hu hc ha hf hα hr hε
  obtain ⟨S,hS,hv'⟩ := finite_passages ht (half_pos hr) hη u
  refine ⟨S.image (fun v => v+b),B,?_,?_⟩
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    exact add_nonneg (hu'.trans (hS v hv)) hb
  intro D hD p z
  obtain ⟨v,hv',x,hx,hz⟩ := hv' D (hu D hD) p (A.act (-b) z)
  exact ⟨v+b,Finset.mem_image_of_mem _ hv',h v (hS v hv') D hD p z ⟨x,hx,hz⟩⟩


end Flows.Anosov.Flow.LeafDistance
