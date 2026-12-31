module

public import Flows.Anosov.Equilibrium.GibbsEntropyBox
public import Flows.Anosov.Sections.SectionBorelOrigins
public import Flows.Anosov.Sections.SectionSpeed

/-! # Projection along weak stable plaques and the orbit integral -/

@[expose] public section
open Set Metric MeasureTheory Real Flows.Framework Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flows.Anosov.Flow LeafDistance Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ}
variable {a R r : ℝ}

/-- Time shift on a weak stable plaque.
For bounded shifts compare the two orbit integrals uniformly in the
duration. For small shifts and close starting points all later pairs
remain close, even without shifting either orbit. -/
theorem projection_bounds (A : Flow M) (hφ : HolderControl φ α K) (ha : 0 < α)
    (ha' : 0 < a) (hR : 0 ≤ R) (hr : 0 < r) (P : ℝ) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ x y : M, ∀ s : ℝ, A.Tracks x y s a R →
      dist x y < δ → |s| < δ → ∀ t : ℝ, 0 ≤ t →
      dist (A.act t x) (A.act t y) < r ∧
      A.logCost φ P t x ≤ A.logCost φ P t y + B := by
  obtain ⟨L,hL,hl⟩ := A.orbit_speed
  obtain ⟨T,hT,h⟩ := contraction_time ha' R (half_pos hr)
  obtain ⟨C,hC,hc⟩ := Records.bounded_times A T
  let δ := min (r/C) (min (r/2/L) 1)
  refine ⟨δ,K+K+K/(a*α)*R^α,by unfold δ; positivity,?_⟩
  intro x y s hx hd hs t ht
  obtain ⟨hs',hs''⟩ := lt_min_iff.mp ((lt_min_iff.mp hs).2)
  constructor
  · rcases le_total t T with h₁|h₁
    · have h₂ := (lt_div_iff₀' hC).mp ((lt_min_iff.mp hd).1)
      exact (hc t ((abs_of_nonneg ht).trans_le h₁) x y).trans_lt h₂
    have h₂ := hl x t (t+s)
    rw [show t-(t+s) = -s by ring,abs_neg] at h₂
    have h₃ := (hx t ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr ha'.le))) hR)
    rw [dist_comm,mul_comm] at h₃
    exact (dist_triangle _ (A.act (t+s) x) _).trans_lt
      (by linarith only [h₂.trans_lt ((lt_div_iff₀' hL).mp hs'),h₃.trans_lt h])
  have hx' : A.Tracks (A.act s x) y 0 a R := by
    intro b hb
    rw [add_zero,A.add]
    exact hx b hb
  have hv := (abs_le.mp (A.total_distortion hx' hφ ha ha' hR ht)).2
  have hw := (abs_le.mp (Visits.shift_bound A (hφ.continuous ha) (B := K)
    (fun x => by simpa using hφ.bound x) s t x)).1
  unfold logCost
  linarith only [hv,hw,mul_le_of_le_one_right hφ.nonneg hs''.le]

variable {U : Passage.Box A}

/-- Tracking in the original chart.
The projected point is on the central unstable arc. Its required
shift equals the stable height of the original point. -/
theorem projection_tracks (U : Passage.Box A) :
    let H := outer_origin U
    ∃ a R : ℝ, 0 < a ∧ 0 ≤ R ∧ ∀ x ∈ U.core, |H.unstableHeight x| ≤ 1 →
      A.Tracks (H.oU (U.b x).1.1 0) x (H.stableHeight x) a R := by
  intro H
  obtain ⟨a,D,ha,hD,g⟩ := outer_tracking U
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A 1
  refine ⟨a,L*D,ha,by positivity,?_⟩
  intro x hx ht t h
  have hn : U.b x ∈ closedBall 0 (2*U.r) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))) hx.2
  have hy := outer_labels U hn
  have he := (g _ hy.1 _ hy.2).1 t h
  have hw := (hl _ ht _ _).trans (mul_le_mul_of_nonneg_left he hL.le)
  change dist (A.act (H.unstableHeight x) (A.act t (H.oU (U.b x).1.1 (U.b x).1.2)))
    (A.act (H.unstableHeight x) (A.act (t + -H.D (U.b x).1.1 (U.b x).1.2)
      (H.oU (U.b x).1.1 0))) ≤ _ at hw
  rw [A.add,A.add,add_comm (H.unstableHeight x) t,← A.add t,(H.recover x hx.1).1,
    show H.unstableHeight x + (t + -H.D (U.b x).1.1 (U.b x).1.2) =
      t + H.stableHeight x by rw [H.relation]; ring,← mul_assoc] at hw
  exact hw

end Flows.Anosov.Equilibrium
