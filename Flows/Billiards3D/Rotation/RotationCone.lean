import Flows.Billiards3D.Rotation.RotationMargins

/-! # Preservation of the secant cone over the full range of advances -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {s h : ℝ}

/-- Source cone. -/
theorem source_cone (hT : T.Adm P) {W : Set (E3 × E3)} {α β : ℝ}
    (hw : W ⊆ T.Omega) (hc : LocalCone α β W) (ha : 0 < α) (hb : 0 ≤ β)
    (hi : ∀ x ∈ W, ∀ y ∈ W, ∃ n, P.M ≤ n ∧ T.SameItinN (n+1) s x y)
    (hf : ∀ x ∈ W, T.NoColAfter (s-P.sf) s x) {ℓ : StdPair}
    (hs : ℓ.leaf ⊆ T.flow s '' W) :
    LocalCone P.aplus (3/4*P.sf) ℓ.leaf := by
  have h := hT.const.secant_block_good hw ha hb hc hi hf
  rw [sub_sub_cancel] at h
  exact ⟨fun _ hx _ hy => h.1 _ (hs hx) _ (hs hy),fun _ hx _ hy => h.2 _ (hs hx) _ (hs hy)⟩

/-- Room. -/
def room (P : Params) (h : ℝ) := 0 < h ∧ h ≤ P.sf/8 ∧ h+P.b ≤ P.sf/4

/-- Cone budget. -/
theorem cone_budget (hr : room P h) {q p Q V : ℝ} (_hq : 0 ≤ q) (hp : 0 ≤ p)
    (hQ : 0 ≤ Q) (hV : 0 ≤ V) (h1 : P.aplus*q ≤ p) (h2 : V ≤ 5/4*p)
    (h3 : Q ≤ q+3/2*h*p)
    (h4 : P.aplus*q^2 + 3/4*P.sf*p^2 ≤ q*p) :
    P.aplus*Q^2+P.b*V^2 ≤ P.aplus*q^2+3/4*P.sf*p^2 := by
  have hh := hr.1
  have ha := P.aplus_pos
  have hb := P.b_pos
  have hx : P.aplus*h*p^2 ≤ (1/24)*p^2 := by
    linarith only [sq_nonneg (2*P.aplus*q-p),mul_le_mul_of_nonneg_left h4 ha.le,
      mul_le_mul_of_nonneg_right hr.2.1 (show 0 ≤ P.aplus*p^2 by positivity)]
  refine le_trans (b := P.aplus*(q+3/2*h*p)^2+P.b*(5/4*p)^2) (by gcongr) ?_
  linarith only [mul_le_mul_of_nonneg_left hx hh.le,
    mul_le_mul_of_nonneg_right hr.2.1 (sq_nonneg p),
    mul_le_mul_of_nonneg_right hr.2.2 (sq_nonneg p),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ h*p by positivity),
    mul_nonneg P.sf_pos.le (sq_nonneg p)]

set_option maxHeartbeats 650000 in
/-- Preserve cone. -/
theorem preserve_cone {I : Type} {D : Set I} {q p Q V : I → E3} (hr : room P h)
    (hc : LocalCone P.aplus (3/4*P.sf) ((fun i => (q i,p i)) '' D))
    (hs : ∀ i ∈ D, ∀ j ∈ D,
      ⟪Q j-Q i,V i⟫ ≤ ⟪q j-q i,p i⟫ ∧
      ‖V j-V i‖ ≤ 5/4*‖p j-p i‖ ∧ ‖Q j-Q i‖ ≤ ‖q j-q i‖+3/2*h*‖p j-p i‖) :
    LocalCone P.aplus P.b ((fun i => (Q i,V i)) '' D) := by
  have pair (i) (hi : i ∈ D) (j) (hj : j ∈ D) :=
    (abs_fl_le_fm_iff _ _).mp (hc.1 _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj))
  have sign (i) (hi : i ∈ D) (j) (hj : j ∈ D) : ⟪Q j-Q i,V i⟫ ≤ 0 :=
    (hs i hi j hj).1.trans (pair i hi j hj).1
  constructor
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    apply (abs_fl_le_fm_iff _ _).mpr
    refine ⟨sign i hi j hj,?_⟩
    have hy := sign j hj i hi
    rw [← neg_sub (Q j),inner_neg_left,neg_nonpos] at hy
    exact hy
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    obtain ⟨h1,h2,h3⟩ := hs i hi j hj
    have h4 := (hs j hj i hi).1
    rw [← neg_sub (Q j),← neg_sub (q j),inner_neg_left,inner_neg_left] at h4
    have h5 : P.aplus*‖q j-q i‖^2+3/4*P.sf*‖p j-p i‖^2 ≤ ⟪q j-q i,p j-p i⟫ :=
      hc.2 (q i,p i) ⟨i,hi,rfl⟩ (q j,p j) ⟨j,hj,rfl⟩
    have h6 : P.aplus*‖q j-q i‖ ≤ ‖p j-p i‖ := by
      rcases (norm_nonneg (q j-q i)).eq_or_lt with hh|hh
      · rw [← hh,mul_zero]; exact norm_nonneg _
      apply le_of_mul_le_mul_left _ hh
      nlinarith [real_inner_le_norm (q j-q i) (p j-p i),
        mul_nonneg P.sf_pos.le (sq_nonneg ‖p j-p i‖)]
    refine (cone_budget hr (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) h6 h2 h3 (h5.trans (real_inner_le_norm _ _))).trans (h5.trans ?_)
    change _ ≤ ⟪Q j-Q i,V j-V i⟫
    rw [inner_sub_right,inner_sub_right]
    linarith

end Flows.Billiards3D.Front.Rotation
