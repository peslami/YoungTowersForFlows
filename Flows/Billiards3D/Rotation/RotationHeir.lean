import Flows.Billiards3D.Rotation.RotationRecent

/-! # Uniform realization of rotated subdisks of a recent heir -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K L : ℝ}

/-- For Lemma 22.5. Recent heir with the stronger cone. -/
structure Recent (T : Table) (P : Params) (ℓ : StdPair) : Prop where
  heir : T.IsPair P ℓ
  strong : LocalCone P.aplus (3/4*P.sf) ℓ.leaf
  short : ∀ u ∈ ℓ.D, T.back (ℓ.phase u) ≤ 9*P.sf/8

/-- Incoming patches on any eligible subdisk. -/
theorem Recent.patches (a : Recent T P ℓ) (hT : T.Adm P) (hh : h ≤ P.sf/8)
    (ha : Centered P ℓ F h)
    (hl : ∀ D ⊆ domain F ℓ, Convex ℝ D → Regular D (delay F ℓ h) (grad F ℓ) L) :
    ∃ i w, ∀ (z : E2) (d : ℝ), ball z d ⊆ domain F ℓ →
      Incoming T P h L F (delay F ℓ h) (grad F ℓ) z d i w := by
  obtain ⟨i,w,hg⟩ := same_ball hT a.heir (by linarith [ha.small,P.sf_pos]) a.short
  refine ⟨i,w,?_⟩
  intro z d hs
  refine ⟨hl _ hs (convex_ball _ _),fun _ hu => (ha.flight (inv_mem (hs hu)).1).2,?_,?_⟩
  · have hsub : (fun x => (source F (delay F ℓ h) (grad F ℓ) h x,
        velocity F (grad F ℓ) 0 x)) '' ball z d ⊆ ℓ.leaf := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨inv F ℓ u,(inv_mem (hs hu)).1,
        Prod.ext (ha.original (hs hu)).2.symm (ha.original (hs hu)).1.symm⟩
    exact ⟨fun _ hx _ hy => a.strong.1 _ (hsub hx) _ (hsub hy),
      fun _ hx _ hy => a.strong.2 _ (hsub hx) _ (hsub hy)⟩
  · intro u hu
    obtain ⟨hx,he⟩ := inv_mem (hs hu)
    obtain ⟨x,hq,hp,hf,ht⟩ := hg _ hx
    have H : ℓ.pos (inv F ℓ u) = x.1 + T.back (ℓ.phase (inv F ℓ u)) • x.2 :=
      congrArg Prod.fst hf
    have V : ℓ.vel (inv F ℓ u) = x.2 := congrArg Prod.snd hf
    have hQ := ha.point_eq hx
    rw [he] at hQ
    refine ⟨x.1,T.back (ℓ.phase (inv F ℓ u))+h,hq,?_,
      ⟨by linarith,by linarith [a.short _ hx]⟩,?_⟩
    · rw [(ha.original (hs hu)).1,V,real_inner_comm];exact hp.le
    · rw [hQ,point,H,V,(ha.original (hs hu)).1,V,delay]
      module

/-- Initial-pair and tangency conclusions on a recent heir.
The enlargement, radius threshold, Lipschitz curvature and boundary
constants are chosen before the heir, plane, disk and tilt. -/
theorem rotated_heir (hT : T.Adm P) (hr : room P h) (hd : P.δ ≤ h/8) (hk : 0 ≤ K) :
    ∃ R ε L B : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ L ∧ 0 < B ∧
    ∀ ℓ, Recent T P ℓ → Lip K ℓ →
    ∃ (F : Plane) (i : Fin T.k) (w : Fin 3 → ℤ), Centered P ℓ F h ∧
      ∀ (z a : E2) (r : ℝ), 0 < r → r ≤ ε → ‖a‖ ≤ ε → ball z (R*r) ⊆ domain F ℓ →
      let p := velocity F (grad F ℓ) a
      let q := front F (delay F ℓ h) (grad F ℓ) z a
      Realized T P q p z (R*r) r L B ∧
      ∀ u ∈ ball z r,
        (∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j y,
          T.radius j + ε ≤ ‖q u+s • p u-T.ctr j y‖) ∧
        -tanS (T.ctr i w) (F.Q u,p u) < -P.sf/2 ∧
        ∀ j y, -P.sf/2 ≤ -tanS (T.ctr j y) (F.Q u,p u) →
          |tanH (T.ctr j y) (T.radius j) (F.Q u,p u)| ≤ ε →
          2*P.sf < -tanS (T.ctr j y) (F.Q u,p u) := by
  obtain ⟨D,hD,hreg⟩ := regular P h hk
  obtain ⟨R,ε,L,B,hR,he,hL,hB,hpair⟩ := rotated hT hr hD
  refine ⟨R,ε,L,B,hR,he,hL,hB,?_⟩
  intro ℓ hℓ hl
  obtain ⟨F,hq,hp⟩ := plane_at (ℓ.pos 0+h • ℓ.vel 0) (ℓ.vel 0) (ℓ.norm_vel _)
  have ha : Centered P ℓ F h := ⟨hℓ.heir.std.isGen.graph,hp,by rw [hq,hp],hd⟩
  obtain ⟨i,w,hpatch⟩ := hℓ.patches hT hr.2.1 ha (hreg ℓ F ha hl)
  exact ⟨F,i,w,ha,fun z a r hpos hs h' hsub =>
    hpair F _ _ z a r i w hpos hs h' (hpatch _ _ hsub)⟩

end Flows.Billiards3D.Front.Rotation
