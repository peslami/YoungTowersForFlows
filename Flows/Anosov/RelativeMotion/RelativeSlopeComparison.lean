module

public import Flows.Anosov.RelativeMotion.RelativeSlopeFlight

/-! # Comparing coefficients along a flight -/

@[expose] public section
open Set Real Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U V : Box A} {x y : Coordinates} {T B : ℝ} {e : ℝ × ℝ}

/-- Transverse image.
Keep the chosen direction and allow a scalar multiplier. -/
theorem direction_step (hx : x ∈ domain A U.b V.b T) (he : Direction e) :
    let F := flight A U.b V.b T
    let p := fderiv ℝ F x (e,0)
    ∃ a : ℝ, p.1 = a • e ∧
      A.pull U.b x.1 e = a * A.pull V.b (F x).1 e + p.2 := by
  intro F p
  have hd := Passage.diagonal U.adapted V.adapted hx (e,0)
  obtain ⟨a,ha⟩ : ∃ a : ℝ, p.1 = a • e := by
    rcases he with he|he
    · have hh : p.1.2 = 0 := hd.2 (by rw [he])
      exact ⟨p.1.1,by rw [he]; ext <;> simp [hh]⟩
    have hh : p.1.1 = 0 := hd.1 (by rw [he])
    exact ⟨p.1.2,by rw [he]; ext <;> simp [hh]⟩
  refine ⟨a,ha,?_⟩
  have h : A.pull U.b x.1 e = (A.coefficients V.b).linear (F x).1 p.1 + p.2 :=
    form_flight U.adapted V.adapted hx e
  rw [h,ha,map_smul,smul_eq_mul,A.pull_linear V.b]

/-- Difference of coefficients.
Use contraction to absorb part of the next difference. -/
theorem compare_directions (hx : x ∈ domain A U.b V.b T) (hy : y ∈ domain A U.b V.b T)
    (he : Direction e)
    (hc : ‖(fderiv ℝ (flight A U.b V.b T) x (e,0)).1‖ ≤ 1/4)
    (hb : |A.pull V.b (flight A U.b V.b T y).1 e| ≤ B) :
    let F := flight A U.b V.b T
    |A.pull U.b x.1 e - A.pull U.b y.1 e| ≤
      (B+1) * ‖fderiv ℝ F x - fderiv ℝ F y‖ +
      (1/4) * |A.pull V.b (F x).1 e - A.pull V.b (F y).1 e| := by
  intro F
  let p := fderiv ℝ F x (e,0)
  let q := fderiv ℝ F y (e,0)
  let D := ‖fderiv ℝ F x - fderiv ℝ F y‖
  obtain ⟨a,ha,hx'⟩ := direction_step hx he
  obtain ⟨b,hb',hy'⟩ := direction_step hy he
  have hp : ‖p-q‖ ≤ D := by
    have h := (fderiv ℝ F x - fderiv ℝ F y).le_opNorm (e,0)
    simpa only [sub_apply,Prod.norm_def,he.unit,norm_zero,
      max_eq_left zero_le_one,mul_one] using h
  have h₁ : |a-b| ≤ D := by
    have h := (norm_fst_le _).trans hp
    rw [Prod.fst_sub,show p.1 = a • e from ha,show q.1 = b • e from hb',
      ← sub_smul,norm_smul,he.unit,mul_one,Real.norm_eq_abs] at h
    exact h
  have h₂ : |p.2-q.2| ≤ D := (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le _).trans hp)
  have h₃ : |a| ≤ 1/4 := by
    rw [ha,norm_smul,he.unit,mul_one,Real.norm_eq_abs] at hc
    exact hc
  rw [hx',hy']
  let X := A.pull V.b (F x).1 e
  let Y := A.pull V.b (F y).1 e
  change |a * X + p.2 - (b * Y + q.2)| ≤ (B+1)*D + (1/4)*|X-Y|
  rw [show a * X + p.2 - (b * Y + q.2) = ((a-b)*Y + (p.2-q.2)) + a*(X-Y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,add_mul,one_mul,mul_comm B]
    exact add_le_add (mul_le_mul h₁ hb (abs_nonneg _) (norm_nonneg _)) h₂
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)

end Flows.Anosov.Relative
