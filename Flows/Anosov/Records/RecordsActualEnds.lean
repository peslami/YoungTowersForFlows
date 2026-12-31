module

public import Flows.Anosov.Records.RecordsBlockEnlargement
public import Flows.Anosov.Records.RecordsReferenceSegment

/-! # Endpoint control for paired passages -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {U : Passage.Box A} {V : Volume M}
    {K n : ℕ} {I Q : ArcCell} {x y z b c d l l' t T B δ : ℝ}

/-- Lifted phase.
The shift along the initial arc costs less than one time unit. -/
theorem lift_phase (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r)
    (hz : z ∈ ball (0:ℝ) U.r) (t : ℝ) :
    (A.act t ∘ arc U x y) z = A.act (t + arcTime U x y z) (disk U.b (z,y)) ∧
      |arcTime U x y z| < 1 := by
  have h := U.short (x,y) (U.toWindow.closed ⟨subset_closure hx,subset_closure hy⟩)
    (z,y) (U.toWindow.closed ⟨subset_closure hz,subset_closure hy⟩)
  refine ⟨?_,h.2⟩
  rw [Function.comp_apply,arc,arcTime,U.adapted.2.2.2.1 _ _ h.1.last,A.add]
  rfl

/-- Both endpoints.
Transfer the estimates to a band containing the reference arc. -/
theorem OnCell.both_ends {R : Band P (K*n) l} (h : OnCell U Q c d R)
    (v : Reference A V) (ht : |t| ≤ T) (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ Icc c d)
    (hg : ∀ z ∈ Q.labels, ∀ i ≤ K*n,
      v.jac i ((A.act t ∘ arc U x y) z) ≤ B*exp (2*δ*i) ∧
      v.jac i ((A.act t ∘ arc U x y) z)/v.jac (K*n:ℕ) ((A.act t ∘ arc U x y) z) ≤
        B*exp (2*δ*((K*n:ℕ) - (i:ℝ)))) :
    R.bothEnds v B δ (T+1) := by
  have hz : Q.left ∈ Q.labels := ⟨le_rfl,Q.lt⟩
  have hu : Q.left ∈ Icc R.a R.b := by rw [h.left,h.right]; exact Ico_subset_Icc_self hz
  have hw : y ∈ Icc R.c R.d := by rwa [h.bottom,h.top]
  have hi := R.inner hu
  have hj := R.stable hw
  rw [h.chart] at hi hj
  obtain ⟨ha,hb⟩ := lift_phase hx hj hi t
  refine ⟨Q.left,hu,y,hw,t+arcTime U x y Q.left,
    (abs_add_le _ _).trans (add_le_add ht hb.le),?_⟩
  dsimp only
  rw [h.chart,← ha]
  exact ⟨fun i hi => (hg _ hz i hi).1,fun i hi => by
    rw [Nat.cast_sub hi]
    exact (hg _ hz i hi).2⟩

/-- Paired record bounds.
Apply nested estimates with the enlarged shift allowance. -/
theorem paired_record_bounds (P : Parameters A) (P' : Parameters A.backward)
    (v : Reference A V) (T : ℝ)
    (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B) (he : P.q * exp (2*δ) < 1)
    (he' : P'.q * exp (2*δ) < 1) :
    ∃ L C H a : ℝ, 0 < L ∧ 0 < C ∧ 0 < H ∧ 0 < a ∧
    ∀ (I : ArcCell) (r : ℝ) (f : ℕ → ℝ → ℝ) (F : ArcPartitions I f r) (U : Passage.Box A)
      (c d : ℝ) (K : ℕ) (R : CellPairs F P P' U c d l l' K) (Z : Set ℝ)
      (t x y : ℝ), |t| ≤ T → x ∈ ball (0:ℝ) U.r → y ∈ Icc c d →
      let γ := A.act t ∘ arc U x y
      let g := height K δ (logJac v γ)
      (∀ n, ∀ Q ∈ (F.atBlock n).cells, (Q.labels ∩ Z).Nonempty → Record g n Q.labels →
        ∀ z ∈ Q.labels, ∀ i ≤ K*n, v.jac i (γ z) ≤ B*exp (2*δ*i) ∧
          v.jac i (γ z)/v.jac (K*n:ℕ) (γ z) ≤ B*exp (2*δ*((K*n:ℕ) - (i:ℝ)))) →
        F.Bounds g R.value Z K L C H a := by
  obtain ⟨L,C,H,a,hL,hC,hH,ha,h⟩ := CellPairs.bounds P P' v (T+1) hl hl' hB he he'
  refine ⟨L,C,H,a,hL,hC,hH,ha,?_⟩
  intro I r f F U c d K R Z t x y ht hx hy γ g hg
  exact h I r f F U c d K R g Z fun n Q hq hr hz =>
    (R.get n Q hq).onCell.both_ends v ht hx hy (hg n Q hq hz hr)

end Flows.Anosov.Records
