module

public import Flows.Anosov.Equilibrium.AppendixArcFormula
public import Flows.Anosov.Conformal.AppendixInteger

/-! # Uniform convergence of both weights on bounded strong leaf segments -/

@[expose] public section
open Filter Real Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a R : ℝ}

/-- Uniform time threshold.
The threshold depends on the tracking bounds and the shift bound.
It works for every flow on the given space and every pressure. -/
theorem uniform_weight_time (hφ : HolderControl φ α K) (hα : 0 < α)
    (ha : 0 < a) (hR : 0 ≤ R) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (B : Flow M) (P : ℝ) (p q : M) (σ : ℝ),
      σ ≤ L → B.Tracks p q σ a R →
      |B.omegaPlus φ P p q σ - (B.logCost φ P (t-σ) q - B.logCost φ P t p)| < ε := by
  have he : Tendsto (fun t : ℝ => K * R^α * (exp (-(a*α)*t) / (a*α))) atTop (𝓝 0) := by
    simpa using (((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos (mul_pos ha hα)))).div_const (a*α)).const_mul (K * R^α))
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually (gt_mem_nhds hε)))
  filter_upwards [eventually_ge_atTop (T+L)] with t ht B P p q σ hs h
  obtain ⟨h0,hb⟩ := hT (t-σ) (by linarith)
  exact (h.tail hφ hα ha hR P (sub_nonneg.mp h0)).trans_lt hb

/-- Strong unstable segment.
Bound separation in negative time using the intrinsic distance. -/
theorem LeafDistance.unstable_segment {p q : M} {σ x y : ℝ} (D : LeafDistance A ℝ a)
    (hx : D.point x = A.act σ p) (hy : D.point y = q) (hl : dist x y ≤ R) :
    A.backward.Tracks p q (-σ) a R := by
  intro b hb
  have k := (D.ambient (-b) y x).trans (D.contract (-b) 0 (neg_nonpos.mpr hb) y x)
  rw [hy,hx,A.add,zero_sub,neg_neg,D.initial,dist_comm y x,mul_comm] at k
  rw [backward_act, backward_act, neg_add, neg_neg]
  exact k.trans (mul_le_mul_of_nonneg_right hl (exp_pos _).le)

/-- Uniform convergence on strong leaf segments.
One threshold suffices for both signed costs and all arclength charts
with the same contraction rate and bounds on shift and length. -/
theorem LeafDistance.uniform_weights (A : Flow M) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (P : ℝ) (p q : M) (σ x y : ℝ), |σ| ≤ L → dist x y ≤ R →
      (∀ S : LeafDistance A.backward ℝ a, S.point x = A.act σ p → S.point y = q →
        |A.omegaPlus φ P p q σ - (A.logCost φ P (t-σ) q - A.logCost φ P t p)| < ε) ∧
      (∀ D : LeafDistance A ℝ a, D.point x = A.act σ p → D.point y = q →
        |A.omegaMinus φ P p q σ - (-Visits.total A φ (-t-σ) q - (t+σ)*P +
          Visits.total A φ (-t) p + t*P)| < ε) := by
  filter_upwards [uniform_weight_time hφ hα ha hR L hε] with t ht P p q σ x y hs hl
  refine ⟨fun S hx hy => ht A P p q σ ((le_abs_self _).trans hs)
    (S.stable_segment hx hy hl), fun D hx hy => ?_⟩
  have h := ht A.backward P p q (-σ) ((neg_le_abs _).trans hs)
    (D.unstable_segment hx hy hl)
  rw [logCost_backward, logCost_backward, sub_neg_eq_add, neg_add_rev, add_comm (-σ),
    ← sub_eq_add_neg] at h
  unfold omegaMinus
  convert h using 1
  ring_nf

/-- Intrinsic distances at integer times.
The initial distance test suffices even outside the chosen local plaque. -/
theorem LeafDistance.Plaques.intrinsic_distance {X : Type} [MetricSpace X]
    {D : LeafDistance A X a} {V : X → Set X} {τ δ L r : ℝ} (h : D.Plaques V τ δ L)
    (hl : 1 ≤ L) (hs : 4*L*r < δ) {p q : X} (hq : dist p q < δ)
    {n : ℕ} (hn : 1 ≤ n)
    (ht : ∀ k : ℕ, k < n → dist (A.act k (D.point p)) (A.act k (D.point q)) < r) :
    (∀ k : ℕ, k < n → D.d k p q < 2*r) ∧ D.d n p q ≤ 2*L*r := by
  have hb : D.Plaques (fun x => {y | dist x y < δ}) δ δ L :=
    ⟨fun _ _ hx => hx,fun _ _ hx => hx,h.step,h.chord⟩
  have hr := dist_nonneg.trans_lt (ht 0 hn)
  have he := hb.intrinsic (zero_lt_one.trans_le hl)
    (show 2*L*r < δ by nlinarith) (p := p) (q := q) hq hn ht
  exact ⟨he.1,he.2.le⟩

end Flows.Anosov.Flow
