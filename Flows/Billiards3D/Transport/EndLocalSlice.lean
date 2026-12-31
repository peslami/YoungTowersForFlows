import Flows.Billiards3D.Fronts.FrontGeometry
import Flows.Billiards3D.Transport.EndLocalRoots

/-! # Admissible points of a terminal chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Two types of section.
Initial states lie in a fixed transverse plane. Later states are reached
one offset after a collision with the indicated lower cosine bound. -/
def Slice (T : Table) (P : Params) (initial : Bool) (t σ : ℝ) (K : Set J) :=
  if initial then ∃ n : E3, ∃ u : ℝ, ‖n‖ = 1 ∧ ∀ a ∈ K,
    a.1 ∈ T.Omega ∧ (∀ i z, T.radius i < ‖a.1.1-T.ctr i z‖) ∧
    a.2 ≤ t ∧ ⟪a.1.1,n⟫ = u ∧ 1/2 ≤ ⟪a.1.2,n⟫
  else ∀ a ∈ K, previous P a.1 ∈ T.MPos ∧ σ ≤ ⟪a.1.2,T.nrm (previous P a.1).1⟫

/-- Previous collision and shifted section. -/
theorem section_mem (ha : T.Adm P) (hx : previous P x ∈ T.MPos) :
    x ∈ T.Sigma P.sf := by
  have he := MPos_subset_M hx
  exact ⟨_,he,by rw [ha.const.sep.flow_eq P.sf_lt_τmin he]; simp [flow0,previous]⟩

/-- Common time and clearance assumptions. -/
theorem regular {K : Set J} (ha : T.Adm P) (hs : Slice T P initial t σ K) (hx : a ∈ K) :
    a.1 ∈ T.Omega ∧ (∀ i z, T.radius i < ‖a.1.1-T.ctr i z‖) ∧
    (initial = true → a.2 ≤ t) ∧ (initial = false → a.1 ∈ T.Sigma P.sf) := by
  cases initial
  · have hm := section_mem ha ((show ∀ a ∈ K, previous P a.1 ∈ T.MPos ∧
      σ ≤ ⟪a.1.2,T.nrm (previous P a.1).1⟫ from hs) _ hx).1
    exact ⟨sigma_subset_Omega P.sf_pos.le hm,
      ha.const.sep.sigma_out P.sf_pos P.sf_lt_τmin hm,by simp,fun _ => hm⟩
  simp only [Slice,ite_true] at hs
  obtain ⟨_,_,_,h⟩ := hs
  obtain ⟨ho,he,ht,_⟩ := h _ hx
  exact ⟨ho,he,fun _ => ht,by simp⟩

/-- Change in the time coordinate for a plane. -/
theorem plane_time {n : E3} (hn : ‖n‖ = 1) (he : ⟪a.1.1,n⟫ = ⟪b.1.1,n⟫)
    (hp : 1/2 ≤ ⟪a.1.2,n⟫) (hb : |b.2-τ| ≤ 1) :
    |a.2-b.2| ≤ 4*dist (Smoothing.chart τ a) (Smoothing.chart τ b) := by
  let d := dist (Smoothing.chart τ a) (Smoothing.chart τ b)
  have hq : |⟪(Smoothing.chart τ a).1-(Smoothing.chart τ b).1,n⟫| ≤ d := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn,mul_one]
    unfold d; rw [dist_eq_norm]; exact norm_fst_le (Smoothing.chart τ a-Smoothing.chart τ b)
  have hr : |⟪a.1.2-b.1.2,n⟫| ≤ d := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn,mul_one]
    unfold d; rw [dist_eq_norm]; exact norm_snd_le (Smoothing.chart τ a-Smoothing.chart τ b)
  have ht := mul_le_mul hb hr (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,inner_sub_left] at ht
  simp only [Smoothing.chart,inner_sub_left,real_inner_smul_left,he] at hq
  have hv := mul_le_mul_of_nonneg_left hp (abs_nonneg (a.2-b.2))
  rw [← abs_of_nonneg (by linarith : 0 ≤ ⟪a.1.2,n⟫),← abs_mul] at hv
  change _ ≤ 4*d
  linarith only [hv,
    show |(a.2-b.2)*⟪a.1.2,n⟫| ≤ 2*d from abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp hq).1,(abs_le.mp hq).2,
        (abs_le.mp ht).1,(abs_le.mp ht).2])]

end Flows.Billiards3D.Front.EndLocal
