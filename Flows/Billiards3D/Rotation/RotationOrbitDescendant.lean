import Flows.Billiards3D.Rotation.RotationOrbitRecorded
import Flows.Billiards3D.Rotation.RotationHistory

/-! # Collision counts on the descendants of a plane front -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {ℓ m : StdPair} {s t K : ℝ} {n : ℕ} {x v : E2}

/-- Common count along a descent.
Within a single step every origin follows the same itinerary.
The counts add even when a cut occurs before the next collision. -/
theorem descent_count (ha : T.Adm P) (hd : T.Descends P ℓ t m)
    (hm : P.IsGenStdPairOf T m) :
    ∃ j : ℕ, ∀ v ∈ m.D, ∃ x ∈ ℓ.D,
      m.phase v = T.flow t (ℓ.phase x) ∧ T.NCol (ℓ.phase x) t j := by
  induction hd with
  | refl =>
    exact ⟨0,fun v hv => ⟨v,hv,(flow_zero _).symm,
      fun k hk => absurd hk (Nat.not_lt_zero k),le_rfl,by simpa [cTime] using not_colBy_zero (ℓ.phase v)⟩⟩
  | @child s t l m hd hc ih =>
    obtain ⟨j,hj⟩ := ih hc.gen
    obtain ⟨i,w,Ds,st,sub⟩ := hc.exists_starStep ha
    obtain ⟨y,hy,_⟩ := sub 0 hm.graph.zero_mem
    obtain ⟨k,hk,_⟩ := st.sameItin hy hy
    refine ⟨j+k,fun v hv => ?_⟩
    obtain ⟨b,hb,he⟩ := sub v hv
    obtain ⟨q,hq,hr,_⟩ := st.sameItin hy hb
    obtain rfl := hq.unique hk
    obtain ⟨x,hx,hf,hn⟩ := hj b (st.subset hb)
    refine ⟨x,hx,?_,hn.concat ?_⟩
    · rw [he,hf,flow_add_const ha.const (x := ℓ.phase x) (ℓ.norm_vel x)
        hd.time_nonneg st.t_nonneg]
    rwa [← hf]

/-- Section after a positive number of collisions.
The initial height has no effect on the next reflected state. -/
theorem reflected_section (ha : T.Adm P) (h : T.IsPre P ℓ) (hx : x ∈ ℓ.D)
    (k : ℕ) :
    (T.Fb P.sf)^[k+1] (T.xf P.sf ℓ.toStdGraph x) =
      flow0 P.sf (T.F^[k+1] (ℓ.phase x)) := by
  have hm (j : ℕ) : T.F^[j+1] (ℓ.phase x) ∈ T.MPos := by
    rw [Function.iterate_succ_apply]
    exact ha.iterate_F_mem
      (post_mem_MPos (ha.const.flight _ (h.mem_Omega ha hx)).1 (ℓ.norm_vel x)) j
  induction k with
  | zero =>
    obtain ⟨w,r,hw⟩ := h.past ha hx
    have hc := ha.hasCol hw.mem
    have he := post_flow0 (P.sf_pos.le.trans hw.le) hw.free hc
    rw [← hw.eq] at he
    rw [Function.iterate_one,(ha.Fb_eq (h.xf_mem ha hx)).1,
      show T.xf P.sf ℓ.toStdGraph x = flow0 P.sf w from hw.piFlat_eq P.sf_pos,
      Table.F,post_flow0 P.sf_pos.le (fun e => hw.free (e.mono hw.le)) hc,← he]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Fb,Table.F,post_flow0 P.sf_pos.le
      (ha.const.sep.not_colBy (MPos_subset_M (hm k)) P.sf_lt_τmin) (ha.hasCol (hm k)),
      Function.iterate_succ_apply' T.F (k+1)]
    exact ha.const.sep.flow_eq P.sf_lt_τmin (MPos_subset_M
      (show T.F (T.F^[k+1] (ℓ.phase x)) ∈ T.MPos by rw [← Function.iterate_succ_apply' T.F (k+1)]; exact hm (k+1)))

/-- Last collision and remaining free flight. -/
theorem last_collision (ha : T.Adm P) (h : T.IsPre P ℓ) (hm : T.IsPair P m)
    (hx : x ∈ ℓ.D) (hv : v ∈ m.D) (he : m.phase v = T.flow t (ℓ.phase x))
    (hn : T.NCol (ℓ.phase x) t (n+1)) :
    T.back (m.phase v) = t-T.cTime (ℓ.phase x) (n+1) ∧
      t < T.cTime (ℓ.phase x) (n+1+1) ∧
      T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[n+1] (T.xf P.sf ℓ.toStdGraph x) := by
  have hM : T.F^[n+1] (ℓ.phase x) ∈ T.MPos := by
    rw [Function.iterate_succ_apply]
    exact ha.iterate_F_mem
      (post_mem_MPos (ha.const.flight _ (h.mem_Omega ha hx)).1 (ℓ.norm_vel x)) n
  have he' := he.trans hn.flow_eq.2
  have hp : 0 < t-T.cTime (ℓ.phase x) (n+1) := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hn.2.1) fun e => ?_
    simp only [← e,flow0,zero_smul,add_zero,Prod.mk.eta] at he'
    apply (hm.isPre.ready ha).not_colNow v hv
    rw [he']
    obtain ⟨i,w,hi,hj⟩ := hM.2
    exact ⟨i,w,hi,hj.ne'⟩
  have hb := back_flow0 hM hp hn.2.2
  refine ⟨by rwa [he'],?_,?_⟩
  · change t < T.cTime (ℓ.phase x) (n+1) + T.tau1 (T.F^[n+1] (ℓ.phase x))
    exact lt_of_not_ge fun e => hn.2.2 ⟨ha.hasCol hM,by linarith⟩
  rw [reflected_section ha h hx,xf,piFlat,he',hb,flow0_flow0]
  congr 1
  ring

end Flows.Billiards3D.Front.Rotation
