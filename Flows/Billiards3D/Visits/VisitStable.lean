import Flows.Billiards3D.Exchange.Coding

/-! # VisitStable -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} (hT : T.FiniteHorizon)
include hT

/-- On outgoing collision states the next collision depends
continuously on the state at every flight free of tangencies. -/
theorem continuous_next {x : E3 × E3} (hx : x ∈ T.M) (hn : T.NoTang x) :
    ContinuousWithinAt T.F T.M x := by
  have hg := offset_separation hT
  have hs := offset_pos hT
  have hl := offset_lt hT
  have hz := hg.flow0_mem_sigma hl hx
  have hp := sigma_subset_Omega hs.le hz
  have hn' := (hg.noTang_flow0 hs hl hx (hasCol_of_finiteHorizon hT (M_subset_Omega hx))).mpr hn
  have hc := (continuousWithinAt_F hp.2.1 (hg.sigma_out hs hl hz)
    (hasCol_of_finiteHorizon hT hp) hn').2
  have hd : ContinuousWithinAt (T.F ∘ flow0 (Section.offset T)) T.M x :=
    hc.comp (continuous_flow0 _).continuousWithinAt (fun _ hy =>
      (sigma_subset_Omega hs.le (hg.flow0_mem_sigma hl hy)).2.1)
  exact hd.congr (fun _ hy => (hg.F_flow0 hs.le hl hy (hasCol_of_finiteHorizon hT (M_subset_Omega hy))).symm)
    (hg.F_flow0 hs.le hl hx (hasCol_of_finiteHorizon hT (M_subset_Omega hx))).symm

set_option maxHeartbeats 600000 in
/-- Reverse the velocity before and after the same return. -/
theorem continuous_prev (u : Orbit T) (i : ℤ) :
    ContinuousWithinAt (T.star ∘ T.F ∘ T.star) T.M (u.col (i+1)) := by
  have hm := MPos_subset_M (u.outgoing (i+1))
  have he := noTang_star_F (u.outgoing i) (u.hit i) (u.clear i)
  rw [u.step] at he
  have hs := (offset_separation hT).continuousOn_star
  have ht : ContinuousWithinAt (T.F ∘ T.star) T.M (u.col (i+1)) :=
    (continuous_next hT (star_mem_M hm) he).comp (hs _ hm) (fun _ hy => star_mem_M hy)
  have hx : ContinuousWithinAt T.star T.M ((T.F ∘ T.star) (u.col (i+1))) :=
    hs _ (F_mem_M (star_mem_M hm))
  exact hx.comp ht (show MapsTo (T.F ∘ T.star) T.M T.M from fun _ hy =>
    F_mem_M (star_mem_M hy))

variable {α : Type} {l : Filter α} {v : α → Orbit T} {u : Orbit T}

/-- Convergence at the central collision implies convergence
at every fixed collision in the lifted itinerary. -/
theorem tendsto_col (h : Tendsto (fun a => (v a).col 0) l (𝓝 (u.col 0))) (i : ℤ) :
    Tendsto (fun a => (v a).col i) l (𝓝 (u.col i)) := by
  induction i using Int.induction_on with
  | zero => exact h
  | succ j ih =>
    have hc := continuous_next hT (MPos_subset_M (u.outgoing j)) (u.clear j)
    have hh := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ih,
      (Eventually.of_forall fun a => MPos_subset_M ((v a).outgoing j))⟩)
    simpa only [Function.comp_def,step] using hh
  | pred j ih =>
    have hc := continuous_prev hT u (-(j:ℤ)-1)
    rw [sub_add_cancel] at hc
    have hh := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ih,
      (Eventually.of_forall fun a => MPos_subset_M ((v a).outgoing (-(j:ℤ))))⟩)
    have he (w : Orbit T) : T.star (T.F (T.star (w.col (-(j:ℤ))))) = w.col (-(j:ℤ)-1) := by
      simpa only [sub_add_cancel] using w.previous (-(j:ℤ)-1)
    simpa only [Function.comp_def,he] using hh

/-- A prescribed finite lifted word is locally constant
among the regular trajectories. -/
theorem fixed_word (u : Orbit T) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Orbit T, dist (v.atSection 0) (u.atSection 0) < r →
      Agree u v (Icc (-(n:ℤ)) n) := by
  let L := comap (fun v : Orbit T => v.atSection 0) (𝓝 (u.atSection 0))
  have h : Tendsto (fun v : Orbit T => v.atSection 0) L (𝓝 (u.atSection 0)) :=
    tendsto_comap
  have he (w : Orbit T) : flow0 (-(Section.offset T)) (w.atSection 0) = w.col 0 := by
    rw [w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero']
  have hc : Tendsto (fun v : Orbit T => v.col 0) L (𝓝 (u.col 0)) := by
    simpa only [Function.comp_def,he] using
      ((continuous_flow0 (-(Section.offset T))).tendsto _).comp h
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  have ht : ∀ᶠ v in L, ∀ i ∈ Finset.Icc (-(n:ℤ)) n, u.ball i = v.ball i := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    have hi := (tendsto_col hT (v := id) (u := u) hc i).fst_nhds
    filter_upwards [hi.eventually (Metric.ball_mem_nhds _ hd.1)] with v hv
    rw [dist_eq_norm] at hv
    exact (ball_of_near (u := v) (w := u) (i := i) hd hv).symm
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp ht)
  refine ⟨r,hr,fun v hv => Polygon.literal_agreement ?_⟩
  exact fun i hi => hb hv v rfl i (Finset.mem_Icc.mpr hi)

/-- A nearby section point admits one common lattice lift
for every index of the prescribed word. -/
theorem local_word {M : Type} [MetricSpace M] [MeasurableSpace M]
    (S : Projection T M) (u : Orbit T) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Orbit T, dist (u.point S 0) (v.point S 0) < r →
      Agree u v (Icc (-(n:ℤ)) n) := by
  obtain ⟨r,hr,h⟩ := fixed_word hT u n
  refine ⟨r,hr,fun v hv => ?_⟩
  rw [point,point,S.metric _ (u.in_model hT 0) _ (v.in_model hT 0)] at hv
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt hv
  have ht : (v.translate a).atSection 0 = tshift a (v.atSection 0) := by
    rw [(v.translate a).shifted hT,v.shifted hT]
    exact flow0_tshift _ _ _
  refine (h (v.translate a) ?_).trans (translate_agree v a _).symm
  rw [ht,dist_comm]
  exact ha

end Flows.Billiards3D.Section.Orbit
