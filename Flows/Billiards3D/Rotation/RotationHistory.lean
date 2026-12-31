import Flows.Billiards3D.Fronts.FrontMove
import Flows.Billiards3D.Rotation.RotationHeir
import Billiard3D.Equidistribution.DiscCollisionDens

/-! # The stronger cone from a common collision history -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {ℓ m m₀ : StdPair} {s t : ℝ} {n : ℕ}

/-- One step. -/
theorem one_step (hT : T.Adm P) (hp : T.HasPast P ℓ) (hc : T.IsChild P ℓ t m)
    (hm : P.IsGenStdPairOf T m) :
    ∃ (k : ℕ) (Y : E2 → E2), P.sf ≤ t ∧ (∀ u ∈ m.D, Y u ∈ ℓ.D ∧
      m.phase u = T.flow t (ℓ.phase (Y u)) ∧
      T.xf P.sf m.toStdGraph u = (T.Fb P.sf)^[k] (T.xf P.sf ℓ.toStdGraph (Y u)) ∧
      T.NoColAfter (t-P.sf) t (ℓ.phase (Y u))) ∧
      ∀ u ∈ m.D, ∀ v ∈ m.D, T.SameItinN k t (ℓ.phase (Y u)) (ℓ.phase (Y v)) := by
  obtain ⟨i,z,Ds,st,sub⟩ := hc.exists_starStep hT
  choose! Y hY he using sub
  have hx (u) (hu : u ∈ m.D) := st.subset (hY u hu)
  have ht (u) (hu : u ∈ m.D) := st.step.noColAfter st.const st.gen (hx u hu)
  have hi (j : ℕ) (hn : ∀ u ∈ m.D, T.NCol (ℓ.phase (Y u)) t j)
      (u) (hu : u ∈ m.D) (v) (hv : v ∈ m.D) :
      T.SameItinN j t (ℓ.phase (Y u)) (ℓ.phase (Y v)) := by
    obtain ⟨a,ha⟩ := st.sameItin (hY u hu) (hY v hv)
    rwa [ha.1.unique (hn u hu)] at ha
  have hf (u) (hu : u ∈ m.D) := hp.flat_child hT hc hm hu (hx u hu) (he u hu)
  rcases hc.cases hT with free|hit
  · have h0 (u) (hu : u ∈ m.D) := free u hu _ (hx u hu) (he u hu)
    refine ⟨0,Y,st.step.le_t,fun u hu => ⟨hx u hu,he u hu,?_,ht u hu⟩,hi 0 ?_⟩
    · exact ((hf u hu).resolve_right fun h => h0 u hu h.1).2.1
    · exact fun u hu => ⟨fun k hk => absurd hk (Nat.not_lt_zero k),st.t_nonneg,
        by simpa [cTime] using h0 u hu⟩
  · have h1 (u) (hu : u ∈ m.D) := hit u hu _ (hx u hu) (he u hu)
    refine ⟨1,Y,st.step.le_t,fun u hu => ⟨hx u hu,he u hu,?_,ht u hu⟩,hi 1 ?_⟩
    · exact ((hf u hu).resolve_left fun h => h.1 (h1 u hu)).2.1
    intro u hu
    have hd := P.τmin_pos
    obtain ⟨_,_,_,hn⟩ := st.step.col _ (hx u hu) ((h1 u hu).mono (by linarith))
    refine ⟨fun k hk => ?_,by simpa [cTime] using (h1 u hu).2,?_⟩
    · obtain rfl : k = 0 := by omega
      exact (h1 u hu).1
    · have hb : ¬ T.ColBy (T.F (ℓ.phase (Y u))) (t-T.tau1 (ℓ.phase (Y u))) :=
        fun h => hn (h.mono (by linarith))
      simpa [cTime] using hb


set_option maxHeartbeats 500000 in
/-- Itinerary. -/
theorem itinerary (hT : T.Adm P) (h₀ : T.IsPair P m₀) (hd : T.Descends P m₀ s ℓ)
    (hg : P.IsGenStdPairOf T ℓ) :
    ∃ (n : ℕ) (Y : E2 → E2), (∀ u ∈ ℓ.D, Y u ∈ m₀.D ∧
      ℓ.phase u = T.flow s (m₀.phase (Y u)) ∧
      T.xf P.sf ℓ.toStdGraph u = (T.Fb P.sf)^[n] (T.xf P.sf m₀.toStdGraph (Y u)) ∧
      T.NoColAfter (s-P.sf) s (m₀.phase (Y u))) ∧
      ∀ u ∈ ℓ.D, ∀ v ∈ ℓ.D, T.SameItinN n s (m₀.phase (Y u)) (m₀.phase (Y v)) := by
  induction hd with
  | refl =>
    have hz (x : E3 × E3) : T.NCol x 0 0 :=
      ⟨fun k hk => absurd hk (Nat.not_lt_zero k),le_rfl,by simpa [cTime] using not_colBy_zero x⟩
    refine ⟨0,id,fun u hu => ⟨hu,(flow_zero _).symm,rfl,?_⟩,
      fun u _ v _ => ⟨hz _,hz _,fun k hk => by omega,fun k _ hk => by omega⟩⟩
    intro k hk
    have h := T.cTime_mono (m₀.phase (id u)) (by omega : 1 ≤ k+1)
    have ha := tau1_pos (hT.const.flight _ (h₀.isPre.mem_Omega hT hu)).1
    simp only [id_eq] at hk h
    simp [cTime] at h hk
    exact (ha.not_ge (h.trans hk)).elim
  | @child s t a b hd hc ih =>
    obtain ⟨n,X,hx,hi⟩ := ih hc.gen
    have hp := (hd.chain hT (h₀.hasPast hT) hc.gen).1
    obtain ⟨k,Y,ht,hy,hj⟩ := one_step hT hp hc hg
    refine ⟨n+k,X ∘ Y,fun u hu => ?_,fun u hu v hv => ?_⟩
    · obtain ⟨h1,h2,h3,h4⟩ := hy u hu
      obtain ⟨h5,h6,h7,_⟩ := hx _ h1
      refine ⟨h5,?_,?_,?_⟩
      · rw [h2,h6,Function.comp_apply,flow_add_const (x := m₀.phase (X (Y u))) hT.const (m₀.norm_vel _) hd.time_nonneg
          (P.sf_pos.le.trans ht)]
      · rw [h3,h7,Function.comp_apply,add_comm n k,Function.iterate_add_apply]
      · have hΩ := hc.gen.mem_Omega (by
          obtain ⟨i,z,Ds,st,_⟩ := hc.exists_starStep hT
          exact st.step.not_colNow) h1
        have h5' := (hT.const.flight _ hΩ).1
        rw [h6] at h5' h4
        have hn := (hi _ h1 _ h1).1
        rw [Function.comp_apply,add_sub_assoc]
        exact hn.noColAfter (hn.restart_hasCol.mp h5') (sub_nonneg.mpr ht) h4
    · have h1 := (hy u hu).1
      have h2 := (hy v hv).1
      apply (hi _ h1 _ h2).concat
      rw [← (hx _ h1).2.1,← (hx _ h2).2.1]
      exact hj _ hu _ hv


/-- Ancestor cone. -/
theorem ancestor_cone (hT : T.Adm P) (h₀ : T.IsPair P m₀) (hp : T.IsPair P ℓ)
    (ha : T.IsAncestor P (n+1) m₀ ℓ) (hn : P.M ≤ n) :
    LocalCone P.aplus (3/4*P.sf) ℓ.leaf := by
  obtain ⟨s,hd,hor⟩ := ha
  obtain ⟨j,Y,hy,hi⟩ := itinerary hT h₀ hd hp.std.isGen
  have hN (u) (hu : u ∈ ℓ.D) : T.xf P.sf ℓ.toStdGraph u =
      (T.Fb P.sf)^[n+1] (T.xf P.sf m₀.toStdGraph (Y u)) := by
    obtain ⟨v,hv,e,f⟩ := hor u hu
    have h := m₀.phase_injective (hT.flow_inj (h₀.isPre.mem_Omega hT hv)
      (h₀.isPre.mem_Omega hT (hy u hu).1) hd.time_nonneg (e.symm.trans (hy u hu).2.1))
    rwa [h] at f
  have hj : j = n+1 := by
    rcases lt_trichotomy j (n+1) with h|h|h
    · refine (hp.not_periodic hT (p := n+1-j) (by omega) fun u hu => ?_).elim
      conv_lhs => rw [(hy u hu).2.2.1]
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le,← hN u hu]
    · exact h
    · refine (hp.not_periodic hT (p := j-(n+1)) (by omega) fun u hu => ?_).elim
      conv_lhs => rw [hN u hu]
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le,← (hy u hu).2.2.1]
  subst j
  let W := (fun u => m₀.phase (Y u)) '' ℓ.D
  have hs : W ⊆ m₀.leaf := by
    rintro _ ⟨u,hu,rfl⟩
    exact m₀.mem_leaf (hy u hu).1
  have hc := h₀.std.isGen.graph.cone
  refine source_cone (W := W) (s := s) hT ?_ ⟨fun _ hx _ hy => hc.1 _ (hs hx) _ (hs hy),
    fun _ hx _ hy => hc.2 _ (hs hx) _ (hs hy)⟩ P.a_pos P.b_pos.le ?_ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact h₀.isPre.mem_Omega hT (hy u hu).1
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨n,hn,hi u hu v hv⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (hy u hu).2.2.2
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,(hy u hu).2.1.symm⟩


/-- Recent of move. -/
theorem recent_of_move {K : ℝ} (hT : T.Adm P) (h₀ : T.IsPair P m₀) (hp : T.IsPair P ℓ)
    (ha : Move T P m₀ ℓ (n+1) t K) (hn : P.M ≤ n)
    (ht : ∀ u ∈ ℓ.D, T.back (ℓ.phase u) ≤ 9*P.sf/8) : Recent T P ℓ := by
  obtain ⟨hd,Y,hy⟩ := ha
  refine ⟨hp,ancestor_cone hT h₀ hp ⟨t,hd,?_⟩ hn,ht⟩
  exact fun u hu => ⟨Y u,(hy _ hu).1,(hy _ hu).2.1,(hy _ hu).2.2.1⟩

end Flows.Billiards3D.Front.Rotation
