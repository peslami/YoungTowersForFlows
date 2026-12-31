import Flows.Billiards3D.Visibility.RegularApproach
import Flows.Billiards3D.Visibility.SimpleGrazing
/-! # A triangle of positive transitions, with no distinctness condition after projection -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

theorem triangle (hT : T.FiniteHorizon) (m : Fin T.k) :
    ∃ b c : Label T, b ≠ (m,0) ∧ c ≠ (m,0) ∧ b ≠ c ∧
      Transition T m b.1 ∧ Transition T m c.1 ∧ Transition T c.1 b.1 := by
  obtain ⟨x,b,c,s,hx,ha,hb,hs,hst,hc,hv,hu⟩ := simple_ray hT m
  have hp := hx.1
  have hi := outgoing_angle hx ha
  have hca : c ≠ (m,0) := by rintro rfl;exact leaves hp ha hi.le hs hc
  have hba : b ≠ (m,0) := by rintro rfl;exact leaves hp ha hi.le hb.1 hb.2.1
  obtain ⟨he,hg⟩ := hit_data (b:=b) hp hb
  obtain ⟨_,hz,he'⟩ := tangent_data (c:=c) hp hc hv
  have hbc : b ≠ c := by rintro rfl;exact hg.ne hz
  obtain ⟨plus,minus⟩ := both_signs (c:=c) hp hs hc hv
  have ho : ∀ᶠ p in 𝓝 x.2, 0 < ⟪(aim x p).2,x.1-T.ctr m 0⟫ := by
    have h : ContinuousAt (fun p => ⟪(aim x p).2,x.1-T.ctr m 0⟫) x.2 := (aim_diff hp).continuousAt.snd.inner (continuousAt_const (y:=x.1-T.ctr m 0))
    exact h.eventually_const_lt (by simpa only [aim_self hp] using hi)
  have hd : ∀ᶠ p in 𝓝 x.2, test b (aim x p) < 0 :=
    ((test_cont b).continuousAt.comp (aim_diff hp).continuousAt).eventually_lt_const
      (by simpa only [Function.comp_apply,aim_self hp] using hg)
  have hf (d : Label T) (h : touch d x 0) : d = (m,0) := by
    unfold touch at h
    rw [zero_smul,add_zero] at h
    exact Table.obstacle_unique h ha
  refine ⟨b,c,hba,hca,hbc,?_,?_,?_⟩
  · apply approach hT hp ha (b:=b) (he.symm ▸ hb.1) {(m,0),b,c}
    · rw [he]
      intro t ht d h
      rcases ht.1.eq_or_lt with e|l
      · exact Or.inl (hf d (e.symm ▸ h))
      rcases ht.2.eq_or_lt with e|g
      · exact Or.inr (Or.inl (Table.obstacle_unique (show touch d x (T.tau1 x) by rwa [← e]) hb.2.1))
      exact Or.inr (Or.inr (hu t ⟨l,g⟩ d h).2)
    refine (plus.and_eventually (ho.and hd)).mono ?_
    rintro p ⟨h,h₁,h₂⟩
    refine ⟨h₁,h₂,?_⟩
    rintro d (rfl|rfl|rfl) hn hm
    · contradiction
    · contradiction
    exact h
  · apply approach hT hp ha (b:=c) (he'.symm ▸ hs) {(m,0),c}
    · rw [he']
      intro t ht d h
      rcases ht.1.eq_or_lt with e|l
      · exact Or.inl (hf d (e.symm ▸ h))
      exact Or.inr (hu t ⟨l,ht.2.trans_lt hst⟩ d h).2
    exact (minus.and_eventually ho).mono fun _ g => ⟨g.2,g.1,by simp⟩
  let y := flow0 s x
  have hy : ‖y.2‖ = 1 := hp
  have hyc : y ∈ T.onO c := hc
  have hb' : T.IsCol y b.1 b.2 (T.tau1 x-s) := by
    apply (isCol_flow0 hs.le (sub_pos.mpr hst)).mpr
    rw [add_sub_cancel]
    exact hb
  obtain ⟨e,h⟩ := hit_data (b:=b) hy hb'
  apply approach hT hy hyc (b:=b) (e.symm ▸ hb'.1) {c,b}
  · rw [e]
    intro t ht d ht'
    rcases ht.1.eq_or_lt with e₀|l
    · unfold touch at ht'
      rw [← e₀,zero_smul,add_zero] at ht'
      exact Or.inl (Table.obstacle_unique ht' hyc)
    rcases ht.2.eq_or_lt with e₁|g
    · subst t
      exact Or.inr (Table.obstacle_unique ht' hb'.2.1)
    have hh : touch d x (s+t) := by
      unfold touch
      rw [add_smul,← add_assoc]
      exact ht'
    have := (hu _ ⟨by linarith,by linarith⟩ d hh).1
    linarith
  have ht : ∀ᶠ p in 𝓝 y.2, test b (aim y p) < 0 :=
    ((test_cont b).continuousAt.comp (aim_diff hy).continuousAt).eventually_lt_const
      (by simpa only [Function.comp_apply,aim_self hy] using h)
  exact ((can_depart hy hyc hv).and_eventually ht).mono fun _ g => ⟨g.1,g.2,by simp⟩

end Visibility
end Flows.Billiards3D.Section.Polygon
end
