import Flows.Billiards3D.RegularOrbits.InvariantCore
/-! # Quantitative and symbolic link tails, with an arbitrary common origin -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

def signedIndex (back : Bool) (n : ℕ) : ℤ := if back then -(n:ℤ) else n

def latticeIncrement (w : Orbit T) (i : ℤ) := (w.ball (i+1)).2 - (w.ball i).2

theorem HalfLink.names {back : Bool} (hl : HalfLink w u back) (j : ℤ) :
    ∀ᶠ n in atTop, w.ball (j + signedIndex back n) = u.ball (j + signedIndex back n) ∧
      latticeIncrement w (j + signedIndex back n) = latticeIncrement u (j + signedIndex back n) := by
  obtain ⟨_,_,_,_,h⟩ := hl
  filter_upwards [eventually_ge_atTop (j.natAbs+1)] with n hn
  have he (i : ℤ) (h₀ : j + signedIndex back n ≤ i) (h₁ : i ≤ j + signedIndex back n + 1) :
      w.ball i = u.ball i := by
    apply (h i ?_).1
    cases back <;> simp [signedIndex] at * <;> omega
  have h₀ := he _ le_rfl (by omega)
  exact ⟨h₀,by rw [latticeIncrement,latticeIncrement,h₀,he _ (by omega) le_rfl]⟩

theorem exponential_envelope (f : ℕ → ℝ) (r : ℝ) (h : ∀ᶠ n in atTop, f n ≤ B * exp (-r * n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, f n ≤ D * exp (-r * n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨D,hD⟩ := ((Finset.range N).finite_toSet.image (fun n : ℕ =>
    f n / exp (-r*n))).bddAbove
  refine ⟨max 1 (max D B),one_pos.trans_le (le_max_left _ _),?_⟩
  intro n
  rcases le_or_gt N n with hn|hn
  · exact (hN _ hn).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
      (exp_pos _).le)
  exact (div_le_iff₀ (exp_pos _)).mp (le_max_of_le_right (le_max_of_le_left
    (hD (mem_image_of_mem _ (Finset.mem_range.mpr hn)))))

/-- The physical collision distance is the maximum of its two coordinate distances. -/
theorem HalfLink.exponential {back : Bool} (hl : HalfLink w u back) (j : ℤ) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ n : ℕ,
      dist (w.col (j + signedIndex back n)) (u.col (j + signedIndex back n)) ≤ D * exp (-r * n) := by
  obtain ⟨B,r,hB,hr,h⟩ := hl
  suffices ∀ᶠ n in atTop, dist (w.col (j + signedIndex back n)) (u.col (j + signedIndex back n)) ≤
        (B * exp (r * |(j:ℝ)|)) * exp (-r * n) by
    obtain ⟨D,hD,hf⟩ := exponential_envelope _ _ this
    exact ⟨D,r,hD,hr,hf⟩
  filter_upwards [eventually_ge_atTop j.natAbs] with n hn
  let i := j + signedIndex back n
  have hs : if back then i ≤ 0 else 0 ≤ i := by
    cases back <;> simp [i,signedIndex] <;> omega
  have hlen : (n:ℝ) ≤ |(j:ℝ)| + |(i:ℝ)| := by
    have hh := abs_sub (i:ℝ) (j:ℝ)
    rw [add_comm]
    apply le_trans _ hh
    simp [i,signedIndex,apply_ite Int.cast]
    split_ifs <;> simp
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,mul_assoc,← exp_add]
  exact (max_le (h i hs).2.1 (h i hs).2.2).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith only [hr,hlen])) hB.le)

theorem HalfLink.flat {back : Bool} (hl : HalfLink w u back) (hT : T.FiniteHorizon) (j : ℤ) :
    ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ n : ℕ,
      dist (w.atSection (j + signedIndex back n)) (u.atSection (j + signedIndex back n)) ≤ D * exp (-r * n) := by
  obtain ⟨D,r,hD,hr,h⟩ := hl.exponential j
  refine ⟨(1+|offset T|)*D,r,by positivity,hr,?_⟩
  intro n
  let i := j + signedIndex back n
  have hc := h n
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hc
  obtain ⟨hq,hv⟩ := max_le_iff.mp hc
  rw [w.shifted hT,u.shifted hT,Prod.dist_eq,dist_eq_norm,dist_eq_norm,mul_assoc]
  change max ‖w.q i + offset T • w.v i - (u.q i + offset T • u.v i)‖ ‖w.v i-u.v i‖ ≤ _
  rw [add_sub_add_comm,← smul_sub,add_mul,one_mul]
  apply max_le
  · refine (norm_add_le _ _).trans (add_le_add hq ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  exact hv.trans (le_add_of_nonneg_right (by positivity))
end Flows.Billiards3D.Section.Polygon
end
