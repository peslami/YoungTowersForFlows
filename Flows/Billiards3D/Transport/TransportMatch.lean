import Flows.Billiards3D.Transport.TransportGuard

/-! # Compatible local cutoff extensions on the retained set -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

/-- Vanishing derivative where the cutoff vanishes. -/
theorem cutJet_zero (_ha : T.Adm P) (_hs : σ ∈ Ioc (0:ℝ) (1/2)) (_hp : ‖x.2‖ = 1)
    (hz : globalCut T P σ x = 0) (initial : Bool) (w : E3) :
    cutJet T P initial σ x w = 0 := by
  have he : fderiv ℝ (globalCut T P σ) x = 0 :=
    IsLocalMin.fderiv_eq_zero (.of_forall fun y => hz.trans_le (globalCut_range T P σ y).1)
  simp [cutJet,verticalTest,cutAngle,he]

/-- Compatibility on both kinds of section. -/
theorem wall_matches (h : EndLocal.Slice T P initial t σ K) (ha : T.Adm P)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hx : a ∈ K) :
    ∃ f : J → ℝ, ContDiffAt ℝ 1 f a ∧ ∀ᶠ y in 𝓝[K] a,
      Smoothing.Matches (fun y => globalCut T P σ y.1)
        (fun y => cutJet T P initial σ y.1) f y := by
  cases initial
  · change ∀ y ∈ K, previous P y.1 ∈ T.MPos ∧
      σ ≤ ⟪y.1.2,T.nrm (previous P y.1).1⟫ at h
    obtain ⟨i,z,ho⟩ := EndLocal.previous_label ha (h a hx).1
    let W := Wall.sphere (T.ctr i z) (T.radius i)
    have hw : ∀ᶠ y in 𝓝[K] a, ‖y.1.2‖ = 1 ∧
        W.D (foot P.sf y.1) = 0 ∧ ⟪y.1.2,W.N (foot P.sf y.1)⟫ ≠ 0 ∧
        W.N (foot P.sf y.1) = T.nrm (previous P y.1).1 := by
      filter_upwards [self_mem_nhdsWithin,ho.filter_mono nhdsWithin_le_nhds] with y hy ho'
      obtain ⟨hp,hc⟩ := h y hy
      have he := ho' hp
      have hn : W.N (foot P.sf y.1) = T.nrm (previous P y.1).1 := (nrm_eq he).symm
      refine ⟨hp.1,?_,by rw [hn]; exact (hs.1.trans_le hc).ne',hn⟩
      change ‖foot P.sf y.1 - T.ctr i z‖ = T.radius i at he
      simp [W,Wall.sphere,he]
    obtain ⟨hp,hd,hn,_⟩ := hw.self_of_nhdsWithin hx
    refine ⟨W.guardTest T P σ P.sf,Wall.guard_smooth ha hs hp hd hn,?_⟩
    filter_upwards [hw] with y hy
    obtain ⟨hp',hd',hn',he⟩ := hy
    have hf := Wall.guard_matches ha hs hp' hd' hn'
    refine ⟨hf.1,hf.2.1,fun w hw => ?_⟩
    simpa only [he,cutJet,Bool.false_eq_true,↓reduceIte] using hf.2.2 w hw
  simp only [EndLocal.Slice,ite_true] at h
  obtain ⟨n,c,_,hf⟩ := h
  let W := Wall.plane n c
  have hw (y : J) (hy : y ∈ K) : ‖y.1.2‖ = 1 ∧
      W.D (foot 0 y.1) = 0 ∧ ⟪y.1.2,W.N (foot 0 y.1)⟫ ≠ 0 := by
    obtain ⟨hp,_,_,hd,hn⟩ := hf _ hy
    exact ⟨hp.2.1,by simp [W,Wall.plane,foot,hd],(hs.1.trans_le (hs.2.trans hn)).ne'⟩
  obtain ⟨hp,hd,hn⟩ := hw a hx
  refine ⟨W.guardTest T P σ 0,Wall.guard_smooth ha hs hp hd hn,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨hp',hd',hn'⟩ := hw y hy
  have hg := Wall.guard_matches ha hs hp' hd' hn'
  refine ⟨hg.1,hg.2.1,fun w hw => ?_⟩
  rw [hg.2.2 w hw]
  simp [cutJet,verticalTest,cutAngle,advance]

end Flows.Billiards3D.Front.Rotation.Transport
