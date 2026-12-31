module

public import Flows.Anosov.Pressure.PlaqueBridgeWindow
public import Flows.Anosov.Pressure.PlaqueLocal

/-! # Transfer of a full interval between two unstable lines -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}
open Normal

/-- Bounded growth at fixed time.
Over one prescribed duration, a unit interval grows by at most
the maximum unstable multiplier on the manifold. -/
theorem fixed_growth (A : Flow M) (ha : 0 < a) (hs : 0 ≤ s) :
    ∃ L > 0, ∀ D : LeafDistance A ℝ a, D.UnitLine → ∀ p x, dist p x < 1 → D.d s p x ≤ L := by
  let _ := A.compact
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image (A.factor_continuous A.unstable_line s).continuousOn
  refine ⟨max L 1,lt_max_of_lt_right one_pos,?_⟩
  intro D hD p x hx
  obtain ⟨z,_,hz⟩ := (hD.arc ha).ratio hs p x
  have hp : 0 < A.un s (D.point z) := A.factor_pos A.unstable_line _ _
  rw [geometric_factor,inv_mul_eq_div,eq_div_iff hp.ne',mul_comm] at hz
  rw [← hz]
  exact (mul_le_of_le_one_right hp.le hx.le).trans
    ((hL (mem_image_of_mem _ (mem_univ _))).trans (le_max_left _ _))

/-- Integral comparison after translation.
Moving both initial points through the same time costs only the
two end intervals in each integral. -/
theorem move_cost {x y : M} {B : ℝ} (hf : HolderControl φ α K) (hα : 0 < α)
    (hs : 0 ≤ s) (h : |total A φ t x - total A φ t y| ≤ B) :
    |total A φ t (A.act s x) - total A φ t (A.act s y)| ≤ B + 4*K*s := by
  have h₁ (z : M) := Visits.shift_bound A (hf.continuous hα) (B := K)
    (fun w => by simpa using hf.bound w) s t z
  simp only [abs_of_nonneg hs] at h₁
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp (h₁ x),abs_le.mp (h₁ y)]

/-- Uniform projection between nearby lines.
Move the interval backward until it fits inside the comparison radius.
Move the projected points forward by the same duration, so that tracking
holds from the first instant and the expense is independent of duration. -/
theorem weighted_transfer (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (r : ℝ) (hε : 0 < ε) :
    ∃ η R B : ℝ, 0 < η ∧ 0 < R ∧ ∀ D ∈ C, ∀ E ∈ C, ∀ p q,
      dist (D.point p) (E.point q) < η → ∀ x : ℝ, dist p x ≤ r →
        ∃ y : ℝ, dist q y ≤ R ∧ ∀ t ≥ 0,
          dist (A.act t (D.point x)) (A.act t (E.point y)) < ε ∧
            |total A φ t (D.point x) - total A φ t (E.point y)| ≤ B := by
  let _ := A.compact
  obtain ⟨ρ,T,B,hρ,h⟩ := weighted_projection A hf hα hε
  obtain ⟨u,hu',h₁⟩ := contraction_time ha r (half_pos hρ)
  let b := max T u
  have hb : 0 ≤ b := hu'.trans (le_max_right _ _)
  obtain ⟨R,hR,hh⟩ := fixed_growth A ha hb
  obtain ⟨η,hη,hi⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (A.spatial (-b)).continuous) _ (half_pos hρ)
  refine ⟨η,R,B+4*K*b,hη,hR,?_⟩
  intro D _ E hE p q hp x hx
  obtain ⟨G,hG,e,he,hd⟩ := hc E hE (-b)
  have h₂ : dist (A.act (-b) (D.point p)) (A.act (-b) (D.point x)) < ρ/2 := by
    have hh' := (D.ambient (-b) p x).trans (D.contract (-b) 0 (neg_nonpos.mpr hb) p x)
    rw [D.initial,zero_sub,neg_neg] at hh'
    refine hh'.trans_lt (lt_of_le_of_lt ?_ h₁)
    exact mul_le_mul (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr ha.le))) hx
      dist_nonneg (exp_pos _).le
  have h₃ : dist (G.point (e q)) (A.act (-b) (D.point x)) < ρ := by
    rw [he]
    refine (dist_triangle _ (A.act (-b) (D.point p)) _).trans_lt ?_
    rw [dist_comm (A.act (-b) (E.point q))]
    exact (add_lt_add (hi hp) h₂).trans_eq (add_halves ρ)
  obtain ⟨y,hy,ht,hw⟩ := h G (hu G hG) (e q) _ h₃
  refine ⟨e.symm y,?_,?_⟩
  · have h₄ := hd b q (e.symm y)
    rw [e.apply_symm_apply,add_neg_cancel,E.initial] at h₄
    exact h₄ ▸ hh G (hu G hG) _ _ hy
  have hey : A.act b (G.point y) = E.point (e.symm y) := by
    have he' := he (e.symm y)
    rw [e.apply_symm_apply] at he'
    rw [he',A.add,add_neg_cancel,A.zero]
  intro t ht'
  have ht₁ := ht (t+b) ((le_max_left T u).trans (le_add_of_nonneg_left ht'))
  rw [← A.add,hey,A.add (t+b),add_neg_cancel_right,dist_comm] at ht₁
  have hw₁ := move_cost hf hα hb (hw t ht')
  rw [hey,A.add,add_neg_cancel,A.zero,abs_sub_comm] at hw₁
  exact ⟨ht₁,hw₁⟩

end Flows.Anosov.Flow.LeafDistance
