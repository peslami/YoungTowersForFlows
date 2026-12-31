import Flows.Billiards3D.Fronts.FrontGrazing
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Smooth exclusion of both sides of each tangency -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- A lifted ball. -/
abbrev BallId (T : Table) := Fin T.k × (Fin 3 → ℤ)

/-- Width at the next impact. -/
def width (d e θ : ℝ) (k : ℕ) := Real.sqrt (d*e)*θ^k

/-- Symmetric radial cutoff. -/
def radial : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
/-- Longitudinal window. -/
def window (P : Params) (r : ℝ) (hr : 0 < r) : ContDiffBump ((P.τmax+r)/2) :=
  ⟨(P.τmax+r)/2,(P.τmax+r)/2 + min (P.sf/4) (1/4),
    by have := P.τmax_pos; positivity,by have := P.sf_pos; exact lt_add_of_pos_right _ (by positivity)⟩

/-- One retained factor. -/
def factor (T : Table) (P : Params) (σ : ℝ) (b : BallId T) (x : Phase) :=
  1 - radial (tanH (T.ctr b.1 b.2) (T.radius b.1) x / σ) *
    window P (T.radius b.1) (T.radius_pos _) (-tanS (T.ctr b.1 b.2) x)

/-- Product on a finite list of lifts. -/
def cut (P : Params) (σ : ℝ) (S : Finset (BallId T)) (x : Phase) :=
  ∏ b ∈ S, factor T P σ b x

/-- Cumulative cutoff. -/
def history (P : Params) (d e θ : ℝ) (S : ℕ → Finset (BallId T)) (x : ℕ → Phase) (k : ℕ) :=
  ∏ j ∈ Finset.range k, cut P (width d e θ j) (S j) (x j)

/-- Adjoining a collision. -/
theorem history_succ (P : Params) (d e θ : ℝ) (S : ℕ → Finset (BallId T)) (x : ℕ → Phase)
    (k : ℕ) : history P d e θ S x 0 = 1 ∧
    history P d e θ S x (k+1) = history P d e θ S x k * cut P (width d e θ k) (S k) (x k) := by
  simp [history,Finset.prod_range_succ]

/-- Range of a single factor. -/
theorem factor_range (T : Table) (P : Params) (σ : ℝ) (b : BallId T) (x : Phase) :
    factor T P σ b x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (ContDiffBump.nonneg _) radial.le_one).trans (ContDiffBump.le_one _)),
   sub_le_self _ (mul_nonneg radial.nonneg (ContDiffBump.nonneg _))⟩

/-- Range of the retained product. -/
theorem cut_range (P : Params) (σ : ℝ) (S : Finset (BallId T)) (x : Phase) :
    cut P σ S x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (factor_range _ _ _ _ _).1),
   (Finset.prod_le_prod₀ (fun _ _ => (factor_range T P σ _ x).1)
    (fun _ _ => (factor_range T P σ _ x).2)).trans (by simp)⟩

variable {S : Finset (BallId T)} {b : BallId T}

/-- Localization of a removed point. -/
theorem removed (hσ : 0 < σ) (h : factor T P σ b x ≠ 1) :
    |tanH (T.ctr b.1 b.2) (T.radius b.1) x| < 2*σ ∧
    tanS (T.ctr b.1 b.2) x < P.sf/4 ∧
    -(P.τmax+T.radius b.1+P.sf/4) < tanS (T.ctr b.1 b.2) x := by
  have h1 : dist (tanH (T.ctr b.1 b.2) (T.radius b.1) x / σ) 0 < radial.rOut := by
    by_contra! hh
    exact h (by rw [factor,radial.zero_of_le_dist hh,zero_mul,sub_zero])
  let f := window P (T.radius b.1) (T.radius_pos _)
  have h2 : dist (-tanS (T.ctr b.1 b.2) x) ((P.τmax+T.radius b.1)/2) < f.rOut := by
    by_contra! hh
    exact h (by rw [factor,f.zero_of_le_dist hh,mul_zero,sub_zero])
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hσ,div_lt_iff₀ hσ] at h1
  rw [Real.dist_eq,abs_lt] at h2
  refine ⟨h1,?_⟩
  unfold f window at h2
  dsimp only at h2
  constructor <;> linarith [min_le_left (P.sf/4) (1/4),min_le_right (P.sf/4) (1/4),P.sf_pos]

/-- Incidence lower bound on the retained set. -/
theorem retained (hσ : 0 < σ) (hb : b ∈ S) (hp : ‖x.2‖ = 1)
    (j : Hit (T.ctr b.1 b.2) (T.radius b.1) x) (ht : j.τ ≤ P.τmax)
    (hc : cut P σ S x ≠ 0) :
    tanH (T.ctr b.1 b.2) (T.radius b.1) x < -σ ∧
      (T.radius b.1)⁻¹ * Real.sqrt σ ≤ -⟪x.2,j.normal⟫ := by
  have hr := T.radius_pos b.1
  have hn := j.norm_normal hr
  have hi := abs_real_inner_le_norm x.2 j.normal
  rw [hp,hn,one_mul] at hi
  have he := (j.tau_explicit hr hp).2.1
  rw [tanTau,← (j.tau_explicit hr hp).1] at he
  have hs := j.τ_nonneg
  have h0 : ⟪x.2,j.normal⟫ ≤ 0 := j.incoming
  have h1 : 0 ≤ -tanS (T.ctr b.1 b.2) x := by nlinarith
  have h2 : -tanS (T.ctr b.1 b.2) x ≤ P.τmax+T.radius b.1 := by
    nlinarith [(abs_le.mp hi).1]
  have h3 : tanH (T.ctr b.1 b.2) (T.radius b.1) x < -σ := by
    by_contra! hh
    apply hc
    apply Finset.prod_eq_zero hb
    rw [factor,radial.one_of_mem_closedBall,ContDiffBump.one_of_mem_closedBall,one_mul,sub_self]
    · rw [mem_closedBall,Real.dist_eq,abs_le]
      change -((P.τmax+T.radius b.1)/2) ≤ _ ∧ _ ≤ (P.τmax+T.radius b.1)/2
      constructor <;> linarith
    · rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
      change _ ≤ 1*σ
      rw [one_mul,abs_le]
      exact ⟨hh,(j.tanH_eq hr hp).le.trans ((neg_nonpos.mpr (sq_nonneg _)).trans hσ.le)⟩
  refine ⟨h3,?_⟩
  rw [(j.tau_explicit hr hp).1,tanCos]
  gcongr
  linarith

/-- Vanishing derivative at a zero. -/
theorem derivative_zero (P : Params) (σ : ℝ) (S : Finset (BallId T))
    (f : ℝ → Phase) {a : ℝ} (h : cut P σ S (f a) = 0) :
    deriv (cut P σ S ∘ f) a = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u =>
    h.le.trans (cut_range P σ S (f u)).1)

end Flows.Billiards3D.Front.Guard
