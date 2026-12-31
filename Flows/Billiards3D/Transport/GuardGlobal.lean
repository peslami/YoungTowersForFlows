import Flows.Billiards3D.Transport.Guard

/-! # Global grazing cutoff on the lifted phase space -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

/-- Smoothness of the finite product. -/
theorem cut_smooth (P : Params) (σ : ℝ) (S : Finset (BallId T)) :
    ContDiff ℝ ∞ (cut P σ S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show cut P σ (∅ : Finset (BallId T)) = fun _ => 1 by ext; simp [cut]]
    exact contDiff_const
  | @insert b S hb ih =>
    have he : cut P σ (insert b S) = fun x => factor T P σ b x * cut P σ S x := by
      ext x
      exact Finset.prod_insert hb
    rw [he]
    refine ContDiff.mul ?_ ih
    have hs : ContDiff ℝ ∞ (tanS (T.ctr b.1 b.2)) :=
      (contDiff_fst.sub contDiff_const).inner ℝ contDiff_snd
    have hp : ContDiff ℝ ∞ (tanPerp (T.ctr b.1 b.2)) :=
      (contDiff_fst.sub contDiff_const).sub (hs.smul contDiff_snd)
    unfold factor
    apply ContDiff.sub contDiff_const
    apply ContDiff.mul
    · apply radial.contDiff.comp
      have hq : ContDiff ℝ ∞ (fun x => ‖tanPerp (T.ctr b.1 b.2) x‖^2) := by
        simpa only [real_inner_self_eq_norm_sq] using hp.inner ℝ hp
      exact (hq.sub contDiff_const).div_const σ
    apply (window P _ (T.radius_pos b.1)).contDiff.comp
    exact hs.neg

variable {X : Phase} {S : Finset (BallId T)}
/-- Grazing cutoff independent of charts. -/
def globalCut (T : Table) (P : Params) (σ : ℝ) (X : Phase) : ℝ :=
  ⨅ S : Finset (BallId T), cut P σ S X

/-- Measurability of the global cutoff. -/
theorem globalCut_meas (T : Table) (P : Params) (σ : ℝ) :
    Measurable (globalCut T P σ) :=
  Measurable.iInf (fun S : Finset (BallId T) => (cut_smooth P σ S).continuous.measurable)

/-- Domination by each finite product. -/
theorem globalCut_le (P : Params) (σ : ℝ) (S : Finset (BallId T)) (X : Phase) :
    globalCut T P σ X ≤ cut P σ S X := by
  apply ciInf_le _ S
  exact ⟨0,by rintro _ ⟨U,rfl⟩; exact (cut_range P σ U X).1⟩

/-- Range of the global cutoff. -/
theorem globalCut_range (T : Table) (P : Params) (σ : ℝ) (X : Phase) :
    globalCut T P σ X ∈ Icc (0:ℝ) 1 :=
  ⟨le_ciInf (fun S => (cut_range P σ S X).1),
    (globalCut_le P σ ∅ X).trans (cut_range P σ ∅ X).2⟩

/-- Agreement with any complete finite list. -/
theorem globalCut_eq (hS : ∀ b, factor T P σ b X ≠ 1 → b ∈ S) :
    globalCut T P σ X = cut P σ S X := by
  classical
  refine le_antisymm (globalCut_le _ _ _ _) (le_ciInf fun U => ?_)
  have he : cut P σ S X = cut P σ (S ∪ U) X := by
    apply Finset.prod_subset Finset.subset_union_left
    intro b _ hb
    exact by_contra fun h => hb (hS _ h)
  rw [he]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_right
    (fun b _ => (factor_range T P σ b X).1) (fun b _ _ => (factor_range T P σ b X).2)

end Flows.Billiards3D.Front.Guard
