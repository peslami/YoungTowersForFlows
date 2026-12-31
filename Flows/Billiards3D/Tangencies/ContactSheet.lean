import Flows.Billiards3D.Tangencies.ContactSlab

/-! # Localizing late small margins to the incoming branch -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

/-- Use the half-open leg to name the incoming branch. A grazing vertex
belongs to the preceding leg only. -/
def IncomingMark (T : Table) (x : Positions) (i : ℤ) (b : Label T) : Prop :=
  ∃ t ∈ Ioc 0 (length x i), ‖x i + t • velocity x i - T.ctr b.1 b.2‖ = T.radius b.1 ∧
    ⟪velocity x i,x i + t • velocity x i - T.ctr b.1 b.2⟫ = 0

namespace Converges
variable {s : ℕ → ℝ}

theorem localize (h : Converges a x z) (hT : T.FiniteHorizon)
    (hs : Tendsto s atTop (𝓝 0)) (i : ℤ) :
    ∀ᶠ n in atTop, ¬ Margins (a n) i (s n) →
      ∃ b : Label T, Grazes T x i b ∧ |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col i)| < s n := by
  let F : Set (Label T) := {b | ‖x i - T.ctr b.1 b.2‖ ≤ T.radius b.1 + length x i + 3}
  have hf : F.Finite := T.finite_near (x i) (fun j => T.radius j + length x i + 3)
  have excl : ∀ᶠ n in atTop, ∀ b ∈ F, |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col i)| < s n →
      (a n).col i ∈ closeFlight b (s n) → Grazes T x i b := by
    refine (eventually_all_finite hf).mpr ?_
    intro b _
    by_contra hbad
    obtain ⟨φ,hφ,hno⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
    simp only [not_imp] at hno
    exact (hno 0).2.2 ((h.subseq hφ).grazing_of_slab (hs.comp hφ.tendsto_atTop)
      (fun j => ⟨(hno j).1,(hno j).2.1⟩))
  filter_upwards [excl,hs.eventually (gt_mem_nhds (pow_pos (offset_pos hT) 2)),
    hs.eventually (gt_mem_nhds one_pos),(h.time i).eventually
      (gt_mem_nhds (show length x i < length x i + 1 by linarith)),
    (h.position i).eventually (Metric.ball_mem_nhds (x i) one_pos)] with n hn hm h1 hl hq
  intro hbad
  obtain ⟨b,hb,ht⟩ := slab_of_failure hT _ _ (le_of_lt hm) hbad
  refine ⟨b,hn b ?_ hb ((closeFlight_iff _ _).mpr ht),hb⟩
  obtain ⟨t,ht,hd⟩ := ht
  have h2 : ‖(a n).q i + t • (a n).v i - T.ctr b.1 b.2‖ ≤ T.radius b.1 + 1 := by
    nlinarith only [hd,h1,T.radius_pos b.1]
  have h3 : ‖(a n).q i - ((a n).q i + t • (a n).v i)‖ ≤ length x i + 1 := by
    rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
      Orbit.v_unit,mul_one]
    exact ht.2.trans (le_of_lt hl)
  have h4 : ‖x i - (a n).q i‖ ≤ 1 := by
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp hq).le
  change ‖x i - T.ctr b.1 b.2‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a n).q i) _).trans
    ((add_le_add h4 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h3 h2))).trans ?_)
  linarith

theorem mark_preceding (h : Converges a x z) {b : Label T}
    (hb : ‖x i - T.ctr b.1 b.2‖ = T.radius b.1)
    (ht : ⟪velocity x i,x i - T.ctr b.1 b.2⟫ = 0) :
    IncomingMark T x (i-1) b := by
  have hz : ⟪velocity x i,T.nrm (x i)⟫ = 0 := by
    rw [Table.nrm_eq hb,real_inner_smul_right,ht,mul_zero]
  have hn : ⟪velocity x (i-1),T.nrm (x i)⟫ = 0 := by
    have hag := (h.direction (i-1)).inner (𝕜 := ℝ) (h.normal i)
    apply tendsto_nhds_unique hag
    have hh := (h.cosine i).neg
    rw [hz,neg_zero] at hh
    exact hh.congr fun n => by simpa only [sub_add_cancel] using ((a n).incoming_cosine (i-1)).symm
  have hp := h.positive (i-1)
  refine ⟨length x (i-1),⟨hp,le_rfl⟩,?_⟩
  rw [← flight hp,sub_add_cancel]
  rw [Table.nrm_eq hb,real_inner_smul_right] at hn
  exact ⟨hb,(mul_eq_zero.mp hn).resolve_left (inv_ne_zero (T.radius_pos _).ne')⟩

/-- At an inserted grazing mark the two endpoint tests are identical.
Even a failure on the outgoing flight is therefore read on the incoming branch. -/
theorem incoming_localize (h : Converges a x z) (hT : T.FiniteHorizon)
    (hs : Tendsto s atTop (𝓝 0)) (i : ℤ) :
    ∀ᶠ n in atTop, ¬ Margins (a n) i (s n) →
      ∃ j : ℤ, (j = i ∨ j = i-1) ∧ ∃ b : Label T, IncomingMark T x j b ∧
        |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col j)| < s n := by
  filter_upwards [h.localize hT hs i,h.label i] with n hn hz
  intro hbad
  obtain ⟨b,⟨t,ht,hb,he⟩,hl⟩ := hn hbad
  rcases ht.1.eq_or_lt with ht0|ht0
  · subst t
    rw [zero_smul,add_zero] at hb he
    refine ⟨i-1,Or.inr rfl,b,h.mark_preceding hb he,?_⟩
    have hid : (a n).ball i = b := hz.trans (Table.obstacle_unique (h.sphere i) hb)
    rw [← hid] at hl ⊢
    change |tanH _ ((a n).radius i) _| < _ at hl ⊢
    rw [signed_start] at hl
    have heq := signed_finish (a n) (i-1)
    rw [sub_add_cancel] at heq
    rw [heq]
    exact hl
  exact ⟨i,Or.inl rfl,b,⟨t,⟨ht0,ht.2⟩,hb,he⟩,hl⟩

end Converges

end Flows.Billiards3D.Section.Polygon
end
