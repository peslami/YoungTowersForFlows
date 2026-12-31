module

public import Flows.Anosov.Scales.ScalesMeasuredRecurrent
public import Flows.Anosov.RelativeMotion.RelativeArcSeries
public import Flows.Anosov.Scales.ScalesLateCarried

/-! # Approaching a witness in label coordinates -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
open MeasureTheory Visits
open scoped ENNReal
variable {V : Volume M} {C δ : ℝ} {R : TestArc P} {h : Reference A V}

/-- Nearby labels.
Require late visits and a single growth bound. -/
def NearLabels (R : TestArc P) (h : Reference A V) (δ x C H : ℝ) :=
  ∀ d > 0, ∃ u ∈ ball x d, u ∈ ball (0:ℝ) R.U.r ∧
    ∃ v ∈ Icc R.a R.b, Late A (disk R.U.b (u,v)) ∧
      ∃ s : ℝ, |s| ≤ H ∧
        ∀ i : ℕ, h.jac i (A.act s (disk R.U.b (u,v))) ≤ C * exp (2*δ*i)

/-- Selection in a disk.
Use the witness coordinates to pull back a sufficiently small open set. -/
theorem near_labels (hx : x ∈ R.I) (hδ : 0 ≤ δ) (hC : 0 < C)
    (hr : ∀ U : Set M, IsOpen U → R.point x ∈ U →
      ∃ p ∈ U, Late A p ∧ ∀ i : ℕ, h.jac i p ≤ C * exp (δ*i)) :
    NearLabels R h δ x C (|R.s|+3) := by
  intro d hd
  let T := |R.s|+3
  let B := ((ball x d ∩ ball (0:ℝ) R.U.r) ×ˢ Ioo R.a R.b) ×ˢ Ioo (-T) T
  have hb : IsOpen B :=
    ((isOpen_ball.inter isOpen_ball).prod isOpen_Ioo).prod isOpen_Ioo
  let t := R.s + R.U.toWindow.heights.u x R.y
  have ht : ((x,R.y),t) ∈ R.U.b.target := R.height _ hx
  have he : R.point x = R.U.b.symm ((x,R.y),t) :=
    (R.point_eq x).trans (R.U.adapted.2.2.2.1 _ _ ht).symm
  have hv := R.inside R.label
  have hh : |t| < T :=
    (abs_add_le _ _).trans_lt (add_lt_add_right
      ((arc_height (U := R.U) (R.inner hx) (R.full (Ioo_subset_Icc_self hv))).trans
        (by norm_num : (2:ℝ) < 3)) _)
  have hn : R.point x ∈ R.U.b.source ∩ R.U.b ⁻¹' B := by
    rw [he]
    refine ⟨R.U.b.map_target ht,?_⟩
    rw [mem_preimage,R.U.b.right_inv ht]
    exact ⟨⟨⟨mem_ball_self hd,R.inner hx⟩,hv⟩,abs_lt.mp hh⟩
  obtain ⟨p,⟨hp,hp'⟩,hl,hg⟩ := hr _ (R.U.b.isOpen_inter_preimage hb) hn
  change R.U.b p ∈ B at hp'
  have hp'' : A.act (R.U.b p).2 (disk R.U.b (R.U.b p).1) = p :=
    (R.U.adapted.2.2.2.1 _ _ (R.U.b.map_source hp)).symm.trans (R.U.b.left_inv hp)
  refine ⟨_,hp'.1.1.1,hp'.1.1.2,_,Ioo_subset_Icc_self hp'.1.2,
    Late.shift (τ := (R.U.b p).2) (by rw [hp'']; exact hl),
    (R.U.b p).2,(abs_lt.mpr hp'.2).le,?_⟩
  intro i
  rw [hp'']
  exact (hg i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hC.le)

end Flows.Anosov.Scales
