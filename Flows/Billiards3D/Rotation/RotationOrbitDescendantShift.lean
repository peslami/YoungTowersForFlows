import Flows.Billiards3D.Rotation.RotationOrbitDescendantInverse

/-! # Contraction from an intermediate shifted section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {ℓ m : StdPair} {s t K : ℝ} {n : ℕ} {x v : E2}
open Angular.Jacobian

/-- Contraction at every positive collision index.
Only the first section requires the separate argument for an initial
front. The remaining count comes from the common inverse chart. -/
theorem shifted_inverse {A : ℝ} {ψ : E2 → E2} {c : E2 → ℝ} {i : ℕ}
    (ha : T.Adm P) (h : T.IsPre P ℓ) (hm : T.IsPair P m)
    (H : Move T P ℓ m n t K) (hψ : Distorted T P ℓ m t A ψ c)
    (hi : 1 ≤ i) (hin : i ≤ n) (hu : u ∈ m.D) (hv : v ∈ m.D) :
    ‖(T.Fb P.sf)^[i] (T.xf P.sf ℓ.toStdGraph (ψ u)) -
      (T.Fb P.sf)^[i] (T.xf P.sf ℓ.toStdGraph (ψ v))‖ ≤
      P.Kf * P.νs P.a^(n-i) * ‖m.pos u-m.pos v‖ := by
  rcases first_section ha h H.descent hm.std.isGen with free|⟨l,r,s,e,hr,hd,hp,hf⟩
  · obtain ⟨y,hy,he,hn⟩ := free _ hu
    have hx := descendant_collisions ha h hm H hy hu he
    have hz : T.NCol (ℓ.phase y) t 0 :=
      ⟨fun j hj => absurd hj (Nat.not_lt_zero j),H.descent.time_nonneg,by simpa [cTime] using hn⟩
    have := hx.unique hz
    omega
  obtain ⟨_,j,Y,hY,hph⟩ := hd.chain ha hp hm.std.isGen
  have h₁ (x) (hx : x ∈ m.D) : T.xf P.sf l.toStdGraph (Y x) =
      T.Fb P.sf (T.xf P.sf ℓ.toStdGraph (ψ x)) := by
    obtain ⟨y,hy,he,he'⟩ := hf _ (hY _ hx).1
    have hz : m.phase x = T.flow t (ℓ.phase y) := by
      rw [hph _ hx,he,e,flow_add_const ha.const (x := ℓ.phase y) (ℓ.norm_vel y) hr hd.time_nonneg]
    have hy' := ℓ.phase_injective (ha.flow_inj (h.mem_Omega ha hy) (h.mem_Omega ha (hψ.mem x hx))
      H.descent.time_nonneg (hz.symm.trans (hψ.phase x hx)))
    rwa [hy'] at he'
  have h₂ (x) (hx : x ∈ m.D) : T.xf P.sf m.toStdGraph x =
      (T.Fb P.sf)^[j+1] (T.xf P.sf ℓ.toStdGraph (ψ x)) := by
    rw [(hY x hx).2.1,h₁ x hx,Function.iterate_succ_apply]
  have h₃ (x) (hx : x ∈ m.D) := (descendant_chart ha h H hψ hx).1
  have hj : j+1 = n := by
    rcases lt_trichotomy (j+1) n with lt|e|gt
    · refine (hm.not_periodic ha (p := n-(j+1)) (by omega) fun y hy => ?_).elim
      conv_lhs => rw [h₂ y hy]
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← h₃ y hy]
    · exact e
    · refine (hm.not_periodic ha (p := j+1-n) (by omega) fun y hy => ?_).elim
      conv_lhs => rw [h₃ y hy]
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel gt.le,← h₂ y hy]
  have hb := (hY u hu).2.2.2 v hv (i-1) (by omega)
  rw [h₁ _ hu,h₁ _ hv,← Function.iterate_succ_apply (T.Fb P.sf) (i-1),
    ← Function.iterate_succ_apply (T.Fb P.sf) (i-1),show (i-1).succ = i by omega,
    show j-(i-1) = n-i by omega] at hb
  exact hb

end Flows.Billiards3D.Front.Rotation
