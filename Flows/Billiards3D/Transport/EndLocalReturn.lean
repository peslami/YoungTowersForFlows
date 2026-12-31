import Flows.Billiards3D.Transport.EndLocalTangent

/-! # Return branches on the closure of retained rays -/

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

variable {K : Set J}

/-- No intervening contact on the retained closure.
A tangency would force the cutoff to vanish throughout a neighborhood. -/
theorem clear (h : Slice T P initial t σ K) (ha : T.Adm P) (hs : 0 < σ)
    (hx : a ∈ K ∩ closure {b | b ∈ K ∧ Guard.globalCut T P σ b.1 ≠ 0})
    {i : Fin T.k} {z : Fin 3 → ℤ} (hz : T.IsCol a.1 i z (T.tau1 a.1)) :
    T.ClearOff {(i,z)} a.1 (T.tau1 a.1) := by
  obtain ⟨hp,ho,_⟩ := regular ha h hx.1
  intro j w hn u hu hu' he
  have hpos : 0 < u := hu.lt_of_ne (by
    intro hh
    subst u
    simp only [zero_smul,add_zero] at he
    exact (ho _ _).ne he.symm)
  by_contra! hv
  have hv' := hv.eq_or_lt.resolve_right (by
    intro hneg
    have hcol : T.IsCol a.1 j w u := ⟨hpos,he,hneg⟩
    have hh := le_antisymm hu' (tau1_le hcol)
    rw [hh] at he
    exact hn (Set.mem_singleton_iff.mpr (obstacle_unique he hz.2.1)))
  have hh := zero_near hs hp.2.1 ⟨hpos,hu'.trans (ha.const.flight _ hp).2⟩ he hv'
  have hw : ∀ᶠ b : J in 𝓝 a, Guard.globalCut T P σ b.1 = 0 :=
    continuous_fst.continuousAt.eventually hh
  have hf := mem_closure_iff_frequently.mp hx.2
  obtain ⟨b,hb,hh'⟩ := (hf.and_eventually hw).exists
  exact hb.2 hh'

/-- Local smooth return.
The extension kills the incoming free tangent. Its derivative on spatial
vectors agrees with the fixed-time derivative modulo the outgoing free tangent. -/
theorem Slice.extension (h : Slice T P initial t σ K) (ha : T.Adm P)
    (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (hx : a ∈ K ∩ closure {b | b ∈ K ∧ Guard.globalCut T P σ b.1 ≠ 0}) :
    ∃ f : J → J, ContDiffAt ℝ 1 f a ∧
      ∀ᶠ y in 𝓝[K] a, Guard.globalCut T P σ y.1 ≠ 0 →
        f y = (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∧
        fderiv ℝ f y ((y.1.2,0),1) = 0 ∧
        ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (j : Hit (T.ctr i z) (T.radius i) y.1),
          j.τ = T.tau1 y.1 → ∀ v : X, ∃ r : ℝ,
          fderiv ℝ f y (v,0) = (fderiv ℝ (flowOne (T.ctr i z) (T.radius i)
            (j.τ+P.sf)) y.1 v,0) + r • (((f y).1.2,0),1) := by
  obtain ⟨i,z,hz⟩ := isCol_tau1 (ha.const.flight _ (regular ha h hx.1).1).1
  have hh := eventually_first_col hz (clear h ha hs.1 hx hz)
  refine ⟨branch (T.ctr i z) (T.radius i) P.sf,branch_smooth (hit hz)
    (T.radius_pos _) hz.inner_normal_neg P.sf,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt.eventually hh)] with y hy he
  intro _
  have hc : T.IsCol y.1 i z (T.tau1 y.1) := he.2.symm ▸ he.1
  exact ⟨branch_return ha (regular ha h hy).1 hc,branch_zero (hit hc)
    (T.radius_pos _) hc.inner_normal_neg P.sf,fun k w j hj v => branch_agree hc k w j hj _ v⟩

end Flows.Billiards3D.Front.EndLocal
