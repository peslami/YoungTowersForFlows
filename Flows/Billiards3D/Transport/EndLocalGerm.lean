import Flows.Billiards3D.Transport.EndLocalProduct

/-! # Local first derivatives of a weighted return -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Smoothing
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {H : J → ℝ} {V : X → E3 → ℝ}

variable {R : J → E3 → ℝ}

/-- A germ on each side of the retained boundary.
Off the closure a constant map suffices. On the closure, differentiate
the actual branch and cancel the derivative of its flight duration. -/
theorem return_germ (ha : T.Adm P) (h : EndLocal.Slice T P initial t σ K)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hx : a ∈ K) (hh : ContDiff ℝ 1 H)
    (hr : ∀ y ∈ K, ∀ i z, T.IsCol y.1 i z (T.tau1 y.1) → R y = response T P H i z y)
    (hH : ∀ y ∈ K, globalCut T P σ y.1 ≠ 0 → Smoothing.FlatAt H (nextSection T P y)) :
    ∃ f : J → J, ContDiffAt ℝ 1 f a ∧
      ∀ᶠ y in 𝓝[K] a, globalCut T P σ y.1 ≠ 0 →
        f y = nextSection T P y ∧ Smoothing.FlatAt (H ∘ f) y ∧
        ∀ w, angularTest (H ∘ f) y w = R y w := by
  by_cases hc : a ∈ closure {y | y ∈ K ∧ globalCut T P σ y.1 ≠ 0}
  · obtain ⟨f,hf,he⟩ := h.extension ha hs ⟨hx,hc⟩
    refine ⟨f,hf,?_⟩
    filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hf.eventually (by simp))] with y hy hy' hdy
    intro hn
    obtain ⟨h₁,h₂,h₃⟩ := hy hn
    have ht : f y = nextSection T P y := h₁
    obtain ⟨i,z,hz⟩ := isCol_tau1 (ha.const.flight _ (EndLocal.regular ha h hy').1).1
    have hg (w : E3) : Smoothing.FlatAt (H ∘ f) y ∧ angularTest (H ∘ f) y w = R y w := by
      obtain ⟨r,hv⟩ := h₃ i z (hit hz) rfl (0,w)
      have hm := compose_at (hdy.differentiableAt one_ne_zero) hh
        (show Smoothing.FlatAt H (f y) from ht.symm ▸ hH y hy' hn) h₂ hv
      rw [hr y hy' i z hz,response]
      rwa [ht] at hm
    exact ⟨ht,(hg 0).1,fun w => (hg w).2⟩
  refine ⟨fun _ => 0,contDiffAt_const,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds hc)] with y hy hn
  exact fun hz => (hn (subset_closure ⟨hy,hz⟩)).elim

/-- Weighted return extension on a compact section. -/
theorem extend_weighted (ha : T.Adm P) (h : EndLocal.Slice T P initial t σ K)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hk : IsCompact K) (hh : ContDiff ℝ 1 H)
    (hr : ∀ y ∈ K, ∀ i z, T.IsCol y.1 i z (T.tau1 y.1) → R y = response T P H i z y)
    (hH : ∀ y ∈ K, globalCut T P σ y.1 ≠ 0 → Smoothing.FlatAt H (nextSection T P y))
    (hz : ∀ y ∈ K, globalCut T P σ y.1 = 0 → ∀ w, V y.1 w = 0)
    (hv : ∀ a ∈ K, ∃ g : J → ℝ, ContDiffAt ℝ 1 g a ∧
      ∀ᶠ y in 𝓝[K] a, Matches (fun y => globalCut T P σ y.1) (fun y => V y.1) g y) :
    ∃ G : J → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ y ∈ K,
      Matches (retainedValue T P σ H) (retainedAngle T P σ H V R) G y := by
  apply extend_test hk
  intro a hx
  obtain ⟨f,hf,hm⟩ := return_germ ha h hs hx hh hr hH
  obtain ⟨g,hg,he⟩ := hv _ hx
  refine ⟨g*(H ∘ f),hg.mul (hh.contDiffAt.comp _ hf),?_⟩
  filter_upwards [hm,he,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hf.eventually (by simp)),
    mem_nhdsWithin_of_mem_nhds (hg.eventually (by simp))] with y h₁ h₂ hy h₃ h₄
  exact retained_match (h₄.differentiableAt one_ne_zero) (h₃.differentiableAt one_ne_zero)
    h₂ (hz _ hy) hh h₁

end Flows.Billiards3D.Front.Rotation.Transport
