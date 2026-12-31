import Billiard3D.Setting.Contact
import Flows.Billiards3D.Transport.EndLocalCutoff

/-! # Stability of the next obstacle on the retained set -/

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

variable {i : Fin T.k} {z : Fin 3 → ℤ}

/-- An intervening tangency gives a zero neighborhood.
The longitudinal coordinate at the contact is strictly inside the
plateau of the cutoff. -/
theorem zero_near (hs : 0 < σ) (hp : ‖x.2‖ = 1) (ht : t ∈ Ioc (0:ℝ) P.τmax)
    (he : ‖x.1+t • x.2-T.ctr i z‖ = T.radius i)
    (hv : ⟪x.2,x.1+t • x.2-T.ctr i z⟫ = 0) :
    ∀ᶠ y in 𝓝 x, Guard.globalCut T P σ y = 0 := by
  have h₁ := (radial hp t (T.ctr i z)).trans hv
  have h₂ := norm_line_sq (c := T.ctr i z) (r := T.radius i) hp t
  rw [he,h₁] at h₂
  have h₃ : tanH (T.ctr i z) (T.radius i) x = 0 := by linarith
  have hc : Continuous (fun y : X => -tanS (T.ctr i z) y) := by unfold tanS; fun_prop
  have hd : Continuous (fun y : X => |tanH (T.ctr i z) (T.radius i) y|) := by
    unfold tanH tanPerp tanS; fun_prop
  have h₄ : -tanS (T.ctr i z) x ∈ Ioo 0 (P.τmax+T.radius i) := by
    constructor <;> linarith [ht.1,ht.2,T.radius_pos i]
  have h₅ : |tanH (T.ctr i z) (T.radius i) x| < σ := by rwa [h₃,abs_zero]
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.eventually_mem h₄),
    hd.continuousAt.eventually (gt_mem_nhds h₅)] with y hy hy'
  refine le_antisymm ((Guard.globalCut_le P σ {(i,z)} y).trans_eq ?_)
    (Guard.globalCut_range _ _ _ _).1
  rw [Guard.cut,Finset.prod_singleton,Guard.factor,Guard.radial.one_of_mem_closedBall,
    ContDiffBump.one_of_mem_closedBall,one_mul,sub_self]
  · rw [mem_closedBall,Real.dist_eq,abs_le]
    change -((P.τmax+T.radius i)/2) ≤ -tanS (T.ctr i z) y - _ ∧
      -tanS (T.ctr i z) y - (P.τmax+T.radius i)/2 ≤ (P.τmax+T.radius i)/2
    dsimp only at hy ⊢
    constructor <;> linarith [hy.1,hy.2]
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hs]
  exact (div_le_one hs).mpr (le_of_lt hy')

/-- Local constancy for retained rays.
If the first transverse collision is preceded by a tangent contact,
the entire cutoff vanishes locally. Otherwise the first obstacle persists. -/
theorem next_label (ha : T.Adm P) (hs : 0 < σ) (hx : x ∈ T.Omega)
    (ho : ∀ i z, T.radius i < ‖x.1-T.ctr i z‖) :
    ∃ i z, ∀ᶠ y in 𝓝 x, Guard.globalCut T P σ y ≠ 0 → T.IsCol y i z (T.tau1 y) := by
  obtain ⟨hc,ht⟩ := ha.const.flight x hx
  obtain ⟨i,z,hz⟩ := isCol_tau1 hc
  refine ⟨i,z,?_⟩
  by_cases h : T.ClearOff {(i,z)} x (T.tau1 x)
  · filter_upwards [eventually_first_col hz h] with y hy
    exact fun _ => hy.2.symm ▸ hy.1
  unfold ClearOff at h
  push Not at h
  obtain ⟨j,w,hn,u,hu,hu',he,hv⟩ := h
  have hp : 0 < u := hu.lt_of_ne (by
    intro hh
    subst u
    simp only [zero_smul,add_zero] at he
    exact (ho _ _).ne he.symm)
  have hv' := hv.eq_or_lt.resolve_right (by
    intro hneg
    have hcol : T.IsCol x j w u := ⟨hp,he,hneg⟩
    have hh := le_antisymm hu' (tau1_le hcol)
    rw [hh] at he
    exact hn (Set.mem_singleton_iff.mpr (obstacle_unique he hz.2.1)))
  filter_upwards [zero_near hs hx.2.1 ⟨hp,hu'.trans ht⟩ he hv'] with y hy
  exact fun h => (h hy).elim

end Flows.Billiards3D.Front.EndLocal
