import Flows.Billiards3D.Rotation.RotationHistory

/-! # A short final step at each collision

Adapted from Billiard3D (Apache License 2.0), Equidistribution/DiscCollisionDens.lean,
Table.exists_step_margin, and Decay/SourceCollision.lean, exists_stepPre.
The stopping rule retains the square-root error in the impact age
and imposes this choice before selecting the cuts. -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {T : Table} {P : Params} {ℓ : StdPair}

/-- The impact window at the stopping step. -/
theorem step_margin (hT : T.Adm P) (hℓ : P.IsGenStdPairOf T ℓ)
    (hr : T.IsReady P.toTableConst ℓ.toStdGraph) :
    ∃ t, T.IsStep P.toTableConst ℓ.toStdGraph t ∧
      ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t → t - T.tau1 (ℓ.phase ξ) ≤ P.sf + P.Cτ P.b * √P.δ := by
  have hP := hT.const
  obtain ⟨s1, s2⟩ := P.small P.b_pos hT.small
  have hτ := P.τmin_pos
  have hsf : P.sf = P.τmin / 4 := rfl
  obtain ⟨first, i, z, hin, hout⟩ := one_obstacle_a hP hℓ hT.small hr
  obtain ⟨G, hG⟩ : ∃ G, G = T.tauG ℓ.toStdGraph := ⟨_, rfl⟩
  rw [← hG] at hin hout
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {s | ∃ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) = s ∧ s < G + P.τmin / 2} :=
    ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀, h₀⟩ := exists_lt_tauG T (W := ℓ.toStdGraph) ⟨0, hℓ.graph.zero_mem⟩
    (by linarith : 0 < P.τmin / 2)
  rw [← hG] at h₀
  have hS₀ : T.tau1 (ℓ.phase ξ₀) ∈ S := by rw [hS]; exact ⟨ξ₀, hξ₀, rfl, h₀⟩
  have ub1 : ∀ s ∈ S, s ≤ P.τmax - P.τmin / 4 := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, -⟩; exact (first ξ hξ).2.2
  have ub2 : ∀ s ∈ S, s ≤ G + P.Cτ P.b * √P.δ := by
    rw [hS]; rintro _ ⟨ξ, hξ, rfl, hlt⟩; exact (hin ξ hξ hlt).2.2
  obtain ⟨Ts, hTs⟩ : ∃ Ts, Ts = sSup S := ⟨_, rfl⟩
  have le1 : Ts ≤ P.τmax - P.τmin / 4 := hTs ▸ csSup_le ⟨_, hS₀⟩ ub1
  have le2 : Ts ≤ G + P.Cτ P.b * √P.δ := hTs ▸ csSup_le ⟨_, hS₀⟩ ub2
  have le3 : ∀ s ∈ S, s ≤ Ts := fun s hs => hTs ▸ le_csSup ⟨_, ub1⟩ hs
  have h₁ := le3 _ hS₀
  have h₂ := (first ξ₀ hξ₀).2.1
  have hwin : ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) (Ts + P.τmin / 4 + P.τmin / 4) →
      T.tau1 (ℓ.phase ξ) < G + P.τmin / 2 := fun ξ hξ hcb => by
    by_contra h
    have := hout ξ hξ (not_lt.1 h)
    linarith [hcb.2]
  refine ⟨Ts + P.τmin / 4, ⟨i, z, by linarith, by linarith, hr.not_colNow, fun ξ hξ hcb => ?_⟩,
    fun ξ hξ hcb => ?_⟩
  · obtain ⟨k1, k2, -⟩ := hin ξ hξ (hwin ξ hξ hcb)
    have k3 := le3 _ (by rw [hS]; exact ⟨ξ, hξ, rfl, hwin ξ hξ hcb⟩)
    refine ⟨k1, (first ξ hξ).2.1.le, by linarith, ?_⟩
    exact hP.sep.not_colBy (MPos_subset_M (post_mem_MPos hcb.1 (ℓ.norm_vel ξ))) (by linarith)
  · have k := (hin ξ hξ (hwin ξ hξ (hcb.mono (by linarith)))).2.1
    linarith

/-- Cut step retaining the impact window. -/
def ShortStep (T : Table) (P : Params) (w : WParams) (θ C : ℝ) : Prop :=
  ∀ ℓ, T.IsPre P ℓ → ∃ (t : ℝ) (𝒢 : Coll),
    T.IsStep P.toTableConst ℓ.toStdGraph t ∧ P.IsGenFamily 𝒢 ∧
    (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
    𝒢.meas = Measure.map (T.flow t) ℓ.meas ∧
    𝒢.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + ENNReal.ofReal C ∧
    ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t → t - T.tau1 (ℓ.phase ξ) ≤ P.sf + P.Cτ P.b * √P.δ

/-- Uniform boundary control with the shorter window. -/
theorem short_steps (T : Table) (c : TableConst) {a : ℝ} (ha : 0 < a) :
    ∃ (w : WParams) (θ C : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ C ∧
      ∀ P₀ : Params, P₀.toTableConst = c → P₀.a = a → ∃ δ₀ > 0, ∀ P : Params,
      P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P → ShortStep T P w θ (C * P.δ⁻¹) := by
  obtain ⟨w, θ, hθ, h⟩ := T.W_step c ha
  have hC : 0 ≤ 12 * (1 + w.Λ) := mul_nonneg (by norm_num) w.one_add_Λ_pos.le
  refine ⟨w, θ, _, hθ, hC, fun P₀ h1 h2 => ?_⟩
  obtain ⟨δ₀, hδ₀, k⟩ := h P₀ h1 h2
  refine ⟨δ₀, hδ₀, fun P hP hδ hT ℓ hℓ => ?_⟩
  obtain ⟨ℓ₀, s, d1, d2, d3⟩ := hℓ.desc
  obtain ⟨t, ⟨i, z, ht⟩, hm⟩ := step_margin hT hℓ.std.isGen (hℓ.ready hT)
  obtain ⟨_, 𝒢, hI, g4⟩ :=
    k P hP hδ hT.const hT.Z_ge hT.c_ge ℓ₀ ℓ s t i z d1 d2 d3 hℓ.std ht
  obtain ⟨g1, g2, g3, -⟩ := id hI
  refine ⟨t, 𝒢, ⟨i, z, ht⟩, g1, g2, g3, g4.trans ?_, hm⟩
  rw [← ENNReal.ofReal_mul hθ.1.le]
  exact ENNReal.ofReal_add_le

/-- The time since impact on a colliding child. -/
theorem last_hit {t : ℝ}
    (hs : T.IsStep P.toTableConst ℓ.toStdGraph t)
    (hm : ∀ ξ ∈ ℓ.D, T.ColBy (ℓ.phase ξ) t → t-T.tau1 (ℓ.phase ξ) ≤ P.sf + P.Cτ P.b * √P.δ)
    (hd : P.Cτ P.b * √P.δ ≤ P.sf/8)
    (u : E2) (hu : u ∈ ℓ.D) (hc : T.ColBy (ℓ.phase u) t) :
    T.back (T.flow t (ℓ.phase u)) ≤ 9*P.sf/8 := by
  obtain ⟨_,_,hs'⟩ := hs
  have ht := P.τmin_pos
  obtain ⟨_,_,hx,hn⟩ := hs'.col u hu (hc.mono (by linarith))
  have hf : ¬ T.ColBy (T.F (ℓ.phase u)) (t-T.tau1 (ℓ.phase u)) :=
    fun h' => hn (h'.mono (by linarith))
  rw [(flow_of_colBy (n := 0) hc hf).trans (flow_eq_flow0 hf),
    back_flow0 (post_mem_MPos hc.1 (ℓ.norm_vel _)) (by linarith) hf]
  linarith [hm u hu hc]

end Flows.Billiards3D.Front.Rotation
