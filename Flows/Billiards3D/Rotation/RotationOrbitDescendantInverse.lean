import Flows.Billiards3D.Rotation.RotationOrbitDescendantTime

/-! # Inverse contraction after the first impact -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {ℓ m : StdPair} {s t K : ℝ} {n : ℕ} {x v : E2}
open Angular.Jacobian

/-- Splitting off the first collision.
The initial graph can lack a common past. Once a step contains a
collision, its child has a common past and the subsequent steps
admit the inverse estimates on the shifted section. -/
theorem first_section (ha : T.Adm P) (h : T.IsPre P ℓ)
    (hd : T.Descends P ℓ t m) (hm : P.IsGenStdPairOf T m) :
    (∀ v ∈ m.D, ∃ x ∈ ℓ.D, m.phase v = T.flow t (ℓ.phase x) ∧ ¬ T.ColBy (ℓ.phase x) t) ∨
      ∃ (l : StdPair) (r s : ℝ), t = r+s ∧ 0 ≤ r ∧ T.Descends P l s m ∧
        T.HasPast P l ∧ ∀ v ∈ l.D, ∃ x ∈ ℓ.D, l.phase v = T.flow r (ℓ.phase x) ∧
          T.xf P.sf l.toStdGraph v = T.Fb P.sf (T.xf P.sf ℓ.toStdGraph x) := by
  induction hd with
  | refl => exact .inl fun v hv => ⟨v,hv,(flow_zero _).symm,not_colBy_zero _⟩
  | @child s t l m hd hc ih =>
    rcases ih hc.gen with prior | ⟨j,r,b,he,hr,hj,hp,hf⟩
    · obtain ⟨i,w,Ds,st,sub⟩ := hc.exists_starStep ha
      have he {v x y : E2} (h₁ : m.phase v = T.flow t (l.phase y))
          (h₂ : l.phase y = T.flow s (ℓ.phase x)) :
          m.phase v = T.flow (s+t) (ℓ.phase x) := by
        rw [h₁,h₂,flow_add_const ha.const (x := ℓ.phase x) (ℓ.norm_vel x)
          hd.time_nonneg st.t_nonneg]
      rcases hc.cases ha with free|hit
      · left
        intro v hv
        obtain ⟨y,hy,hv'⟩ := sub v hv
        obtain ⟨x,hx,hy',hn⟩ := prior y (st.subset hy)
        refine ⟨x,hx,he hv' hy',fun hcol => ?_⟩
        have hf := free v hv y (st.subset hy) hv'
        rw [hy',flow_eq_flow0 hn] at hf
        have ht := tau1_flow0 hd.time_nonneg hn hcol.1
        exact hf ⟨(hasCol_flow0 hd.time_nonneg hn).mpr hcol.1,
          by linarith only [ht,hcol.2]⟩
      right
      have hp : T.HasPast P m := by
        rcases st.hasPast hm sub with hp | ⟨hn,_⟩
        · exact hp
        obtain ⟨y,hy,e⟩ := sub 0 hm.graph.zero_mem
        exact (hn y hy (hit _ hm.graph.zero_mem _ (st.subset hy) e)).elim
      refine ⟨m,s+t,0,(add_zero _).symm,add_nonneg hd.time_nonneg st.t_nonneg,.refl,hp,?_⟩
      intro v hv
      obtain ⟨y,hy,hv'⟩ := sub v hv
      obtain ⟨x,hx,hy',hn⟩ := prior y (st.subset hy)
      have hf := hit v hv _ (st.subset hy) hv'
      have hw := (st.child_col hm sub hv hy hv' hf).2
      have hh : T.F (l.phase y) = T.F (ℓ.phase x) := by
        rw [hy',flow_eq_flow0 hn]
        exact post_flow0 hd.time_nonneg hn (ha.const.flight _ (h.mem_Omega ha hx)).1
      refine ⟨x,hx,he hv' hy',?_⟩
      have hg : T.xf P.sf m.toStdGraph v = flow0 P.sf (T.F (l.phase y)) :=
        hw.piFlat_eq P.sf_pos
      rw [hg,hh]
      exact (reflected_section ha h hx 0).symm
    exact .inr ⟨j,r,b+t,by rw [he,add_assoc],hr,hj.child hc,hp,hf⟩

end Flows.Billiards3D.Front.Rotation
