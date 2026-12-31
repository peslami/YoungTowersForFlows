import Flows.Billiards3D.Transport.EndLocalNext

/-! # Reflected state in terms of the simultaneous chart -/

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

open Flows.Billiards3D.Section.Curvature

/-- Outgoing velocity. -/
theorem reflected (hx : T.HasCol x) :
    (T.post x).2 = reflect (T.nrm (T.post x).1) x.2 := by
  change (T.F x).2 = _
  rw [F_eq hx,post_fst hx,reflect_apply,real_inner_comm]
/-- Comparison after reflection. -/
theorem post_gap (ha : T.Adm P) (hx : x ∈ T.Omega) (hy : y ∈ T.Omega) :
    ‖T.post x-T.post y‖ ≤
      (1+4*normalCost T P)*‖(T.post x).1-(T.post y).1‖ + ‖x.2-y.2‖ := by
  have h₁ := (ha.const.flight _ hx).1
  have h₂ := (ha.const.flight _ hy).1
  have hp := post_mem_MPos h₁ hx.2.1
  have hq := post_mem_MPos h₂ hy.2.1
  have unit {w : X} (hw : w ∈ T.MPos) : ‖T.nrm w.1‖ = 1 := by
    obtain ⟨_,_,he,_⟩ := hw.2
    exact norm_nrm he
  have he := normal_lip ha hp hq
  let n := T.nrm (T.post x).1
  let m := T.nrm (T.post y).1
  have hv : ‖reflect n x.2-reflect m x.2‖ ≤ 4*‖n-m‖ := by
    refine ((reflect n-reflect m).le_opNorm x.2).trans ?_
    rw [hx.2.1,mul_one]
    exact reflect_difference (unit hp) (unit hq)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,reflected h₁,reflected h₂]
  constructor
  · linarith only [he,norm_nonneg (n-m),norm_nonneg (x.2-y.2)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (reflect m x.2) _).trans ?_
  rw [← map_sub,reflect_isometry (unit hq)]
  linarith only [he,hv,norm_nonneg ((T.post x).1-(T.post y).1)]

/-- Uniform duration bound from the reference time. -/
theorem absolute (ht : |a.2-τ| ≤ 1) (hu : t-a.2 ∈ Icc (-P.sf) P.τmax) :
    |t-τ| ≤ depth P := by
  unfold depth
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,hu.1,hu.2,P.sf_pos,P.τmax_pos]

/-- Post-collision constant. -/
def jump (T : Table) (P : Params) :=
  (1+4*normalCost T P)*(1+depth P+duration T P)+1

/-- Position and velocity after impact.
The duration bound is used only up to the impact. -/
theorem impact_gap (ha : T.Adm P) (hx : a.1 ∈ T.Omega) (hy : b.1 ∈ T.Omega)
    (ht : |a.2-τ| ≤ 1) {d : ℝ}
    (hd : dist (Smoothing.chart τ a) (Smoothing.chart τ b) ≤ d)
    (he : |a.2+T.tau1 a.1-(b.2+T.tau1 b.1)| ≤ duration T P*d) :
    ‖T.post a.1-T.post b.1‖ ≤ jump T P*d := by
  have hn : 0 ≤ normalCost T P := (inv_pos.mpr T.rmin_pos).le.trans (le_max_left _ _)
  have hu : 0 ≤ depth P := by
    unfold depth
    linarith [P.sf_pos,P.τmax_pos]
  have hh := absolute (P := P) (t := a.2+T.tau1 a.1) ht
    (by rw [add_sub_cancel_left]; exact ⟨by linarith [P.sf_pos,T.tau1_nonneg a.1],
      (ha.const.flight _ hx).2⟩)
  rw [dist_eq_norm] at hd
  have hq : ‖(T.post a.1).1-(T.post b.1).1‖ ≤ (1+depth P+duration T P)*d := by
    rw [post_fst (ha.const.flight _ hx).1,post_fst (ha.const.flight _ hy).1,
      ← point a τ,← point b τ,add_mul (1+depth P)]
    have hm := flight_gap (Smoothing.chart τ a) (Smoothing.chart τ b) hy.2.1
      (a.2+T.tau1 a.1-τ) (b.2+T.tau1 b.1-τ)
    rw [sub_sub_sub_cancel_right] at hm
    exact (norm_fst_le _).trans (hm.trans (add_le_add (mul_le_mul
      (add_le_add le_rfl hh) hd (norm_nonneg _) (by positivity)) he))
  refine (post_gap ha hx hy).trans ?_
  rw [jump,add_mul _ 1,one_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) ((norm_snd_le _).trans hd)

end Flows.Billiards3D.Front.EndLocal
