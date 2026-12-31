import Flows.Billiards3D.Transport.TransportMatch
import Flows.Billiards3D.Transport.EndLocalGerm

/-! # Compactly supported return test with its angular derivative -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Smoothing
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {H : J → ℝ} {V : X → E3 → ℝ}

/-- Test for the next retained impact.
The derivative is taken on the original section at fixed arrival time.
It includes the derivative of the cutoff on that section. -/
theorem weighted_return (ha : T.Adm P) (h : EndLocal.Slice T P initial t σ K)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hk : IsCompact K) (hh : ContDiff ℝ 1 H)
    (hH : ∀ y ∈ K, globalCut T P σ y.1 ≠ 0 → Smoothing.FlatAt H
      (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf)) :
    ∃ G : J → ℝ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ y ∈ K,
      Smoothing.FlatAt G y ∧
      G y = globalCut T P σ y.1 * H (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∧
      ∀ i z, T.IsCol y.1 i z (T.tau1 y.1) → ∀ w : E3, ⟪w,y.1.2⟫ = 0 →
        angularTest G y w =
          cutJet T P initial σ y.1 w * H (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) +
          globalCut T P σ y.1 *
            fderiv ℝ H (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf)
              (fderiv ℝ (flowOne (T.ctr i z) (T.radius i) (T.tau1 y.1+P.sf)) y.1 (0,w),0) := by
  obtain ⟨R,hr⟩ := response_on ha h H
  obtain ⟨G,hG,hc,hm⟩ := extend_weighted ha h hs hk hh hr hH
    (fun y hy hz => cutJet_zero ha hs (EndLocal.regular ha h hy).1.2.1 hz initial)
    (fun _ hy => wall_matches h ha hs hy)
  refine ⟨G,hG,hc,?_⟩
  intro y hy
  obtain ⟨he,hf,hg⟩ := hm _ hy
  refine ⟨hf,he,?_⟩
  intro i z hz w hw
  rw [hg w hw,retainedAngle,hr y hy i z hz]
  rfl

end Flows.Billiards3D.Front.Rotation.Transport
