module

public import Flows.Anosov.Scales.VisitsClosedLevel
public import Flows.Anosov.Visits.VisitsReferenceShift

/-! # Improper integral on a fixed reference arc -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable {F χ : M → ℝ} {η H : ℝ}

/-- Comparison at a common label.
Combine the stable displacement with two changes of time origin. -/
theorem core_improper (hη : 0 < η) (hF : Framework.HolderControl F η H)
    {y : ℝ} (hy : y ∈ labels U) (t : ℝ) :
    ∃ C > 0, ∀ p ∈ U.core,
      improper A F (strong (outer_origin U) (((U.b p).1.1,y),t)) ≤
        ENNReal.ofReal C * improper A F p := by
  obtain ⟨B,c,hB,hc,hg⟩ := Plante.rates A
  obtain ⟨L,hL,hl⟩ := disk_bound U t
  let D := H*B^η*(c*η)⁻¹ + 2*H + 2*H*(L+1)
  refine ⟨exp D,exp_pos _,?_⟩
  intro p hp
  let x := (U.b p).1.1
  let z := (U.b p).1.2
  let s := (U.b p).2
  let R := outer_origin U
  let r := A.advance U.b (x,z) (x,y) 0
  have hw : U.b p ∈ ball (0:Coordinates) U.r := hp.2
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hw
  have hx := inner_labels U ((max_lt_iff.mp (max_lt_iff.mp hw).1).1 : x ∈ ball (0:ℝ) U.r)
  have hz := inner_labels U ((max_lt_iff.mp (max_lt_iff.mp hw).1).2 : z ∈ ball (0:ℝ) U.r)
  have hs : |s| ≤ 1 := by
    have h := (max_lt_iff.mp hw).2
    change dist s (0:ℝ) < U.r at h
    rw [Real.dist_eq,sub_zero] at h
    exact h.le.trans U.size
  have h₁ : (x,z) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hz)
  have h₂ : (x,y) ∈ closedBall (0:ℝ × ℝ) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hx) (mem_closedBall.mp hy)
  obtain ⟨hu,hr⟩ := U.short _ h₁ _ h₂
  have hd (a : ℝ) (ha : 0 ≤ a) := hu.stable U.adapted (hg a ha).1 rfl
  have hp' : p = A.act s (disk U.b (x,z)) :=
    (U.b.left_inv hp.1).symm.trans (U.adapted.2.2.2.1 _ _ (U.b.map_source hp.1))
  have hq : |t+R.u x y-r| ≤ L+1 :=
    (abs_sub _ _).trans (add_le_add (hl x hx y hy) hr.le)
  apply improper_le
  intro a ha
  have h₃ := forward_ratio hF hη hB.le hc hd (le_refl 0) a ha
  have h₄ := shift_bound A (hF.continuous hη) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) s a (disk U.b (x,z))
  have h₅ := shift_bound A (hF.continuous hη) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) (t+R.u x y-r) a (U.b.symm ((x,y),r))
  rw [A.zero,A.zero,U.adapted.2.2.2.1 _ _ hu.1.last,mul_zero,exp_zero,mul_one] at h₃
  rw [← hp'] at h₄
  rw [U.adapted.2.2.2.1 _ _ hu.1.last,A.add,sub_add_cancel] at h₅
  change total A F a (strong R ((x,y),t)) - total A F a p ≤ D
  simp only [strong,Heights.oU,A.add,disk,D] at h₄ ⊢
  linarith only [abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅,
    mul_le_mul_of_nonneg_left hs hF.nonneg,mul_le_mul_of_nonneg_left hq hF.nonneg]

end Flows.Anosov.Visits
