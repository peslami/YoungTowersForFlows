import Flows.Billiards3D.Transport.EndLocalPrevious

/-! # Injectivity and clock control in a local flight chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

variable {K : Set J}

/-- Uniform clock bound in a local chart. -/
theorem Slice.time (h : Slice T P initial t σ K) (ha : T.Adm P)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hx : a ∈ K) :
    ∃ U ∈ 𝓝 a, ∀ b ∈ K ∩ U, ∀ c ∈ K ∩ U,
      |b.2-c.2| ≤ duration T P *
        dist (Smoothing.chart a.2 b) (Smoothing.chart a.2 c) / σ := by
  have ht : ∀ᶠ b : J in 𝓝 a, |b.2-a.2| ≤ 1 := by
    filter_upwards [ball_mem_nhds a zero_lt_one] with b hb
    have hh := (norm_snd_le (b-a)).trans (show ‖b-a‖ ≤ 1 by
      rw [← dist_eq_norm]; exact (mem_ball.mp hb).le)
    exact hh
  cases initial
  · simp only [Slice,Bool.false_eq_true,ite_false] at h
    obtain ⟨i,z,hh⟩ := previous_label ha (h a hx).1
    refine ⟨_,(ht.and hh : ∀ᶠ b : J in 𝓝 a, _),?_⟩
    intro b hb c hc
    obtain ⟨hp,hq,hr,hu⟩ := old ha hs hb.2.1 (h b hb.1).1 (h b hb.1).2 (hb.2.2 (h b hb.1).1)
    obtain ⟨hp',hq',hr',hu'⟩ := old ha hs hc.2.1 (h c hc.1).1 (h c hc.1).2 (hc.2.2 (h c hc.1).1)
    have he := clock_gap (speed_range T hs) hp hp' hq hq' hr hr'
      (.inl ⟨hu,(speed_range T hs).1.le.trans hu'⟩)
    rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at he
    exact he.trans (duration_bound T P hs dist_nonneg)
  simp only [Slice,ite_true] at h
  obtain ⟨n,u,hn,h⟩ := h
  refine ⟨_,ht,?_⟩
  intro b hb c hc
  have he := plane_time hn ((h b hb.1).2.2.2.1.trans (h c hc.1).2.2.2.1.symm)
    (h b hb.1).2.2.2.2 hc.2
  exact (he.trans (le_div_self (by positivity) hs.1 (by linarith [hs.2]))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (duration_le T P) dist_nonneg) hs.1.le)

/-- Local injectivity in simultaneous coordinates. -/
theorem Slice.injective (h : Slice T P initial t σ K) (ha : T.Adm P)
    (hs : σ ∈ Ioc (0:ℝ) (1/2)) :
    ∀ a ∈ K, ∃ r > 0, InjOn (Smoothing.chart a.2) (K ∩ ball a r) := by
  intro a hx
  obtain ⟨U,hU,hw⟩ := h.time ha hs hx
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,?_⟩
  intro b hb c hc he
  have ht := hw b ⟨hb.1,hu hb.2⟩ c ⟨hc.1,hu hc.2⟩
  rw [he,dist_self,mul_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at ht
  have hp := congrArg Prod.snd he
  change b.1.2 = c.1.2 at hp
  have hq := congrArg Prod.fst he
  simp only [Smoothing.chart,ht,hp,sub_left_inj] at hq
  exact Prod.ext (Prod.ext hq hp) ht

end Flows.Billiards3D.Front.EndLocal
