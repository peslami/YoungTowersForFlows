import Flows.Billiards3D.Transport.EndLocalWindow

/-! # Uniform local regularity of the retained terminal test -/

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

/-- Lipschitz bound in simultaneous flight coordinates.
A common constant works for both kinds of section and all observation
times. Across changes of the next obstacle, the cutoff vanishes locally. -/
theorem local_test (ha : T.Adm P) :
    ∃ C > 0, ∀ {K : Set J} {initial : Bool} {t σ L : ℝ},
      Slice T P initial t σ K → σ ∈ Ioc (0:ℝ) (1/2) →
      ∀ {hT : T.FiniteHorizon} {g : Phase T → ℝ}, FlowTest (flow hT) L g →
        LocalBound K (fun a => test hT P initial t σ g a.1 a.2) (C*L/σ) := by
  obtain ⟨C,hC,hh⟩ := cutoff ha
  have hD : 0 ≤ duration T P := by linarith [duration_le T P]
  have ho := observation_pos T P
  have hf := P.sf_pos
  let B := 2*duration T P/P.sf + observation T P
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C+B,by positivity,?_⟩
  intro K initial t σ L h hs hT g hg a ha'
  have hL := zero_le_one.trans hg.constant
  obtain ⟨U,hU,h₁⟩ := hh h hs a ha'
  obtain ⟨V,hV,h₂⟩ := h.time ha hs ha'
  obtain ⟨hp,he,_⟩ := regular ha h ha'
  obtain ⟨i,z,hz⟩ := next_label ha hs.1 hp he
  have ht : ∀ᶠ b : J in 𝓝 a, |b.2-a.2| ≤ 1 := by
    filter_upwards [ball_mem_nhds a zero_lt_one] with b hb
    exact (norm_snd_le (b-a)).trans (show ‖b-a‖ ≤ 1 by
      rw [← dist_eq_norm]; exact (mem_ball.mp hb).le)
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hU hV) (ht.and (continuous_fst.continuousAt.eventually hz)))
  refine ⟨r,hr,?_⟩
  intro b hb c hc
  obtain ⟨⟨hu,hv⟩,ht',hj⟩ := hw hb.2
  obtain ⟨⟨hu',hv'⟩,ht'',hj'⟩ := hw hc.2
  let d := dist (Smoothing.chart a.2 b) (Smoothing.chart a.2 c)
  have hd : 0 ≤ d := dist_nonneg
  have hg' := Guard.globalCut_range T P σ c.1
  have hq : |Guard.globalCut T P σ c.1| ≤ 1 := by rw [abs_of_nonneg hg'.1]; exact hg'.2
  have he' := h₁ b ⟨hb.1,hu⟩ c ⟨hc.1,hu'⟩
  have hσ := hs.1
  refine (extended (D := B*L*(d/σ)) (by positivity) hq
    (piece_bound hg P initial t b) (piece_bound hg P initial t c) he' ?_).trans ?_
  · exact fun h₃ h₄ => retained h ha hs hg hb.1 hc.1 ht' ht'' h₃ h₄ (hj h₃) (hj' h₄)
      (h₂ b ⟨hb.1,hv⟩ c ⟨hc.1,hv'⟩)
  change C*d/σ + _ ≤ _*d
  refine (add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ C*d/σ)
    hg.constant) le_rfl).trans_eq ?_
  ring

end Flows.Billiards3D.Front.EndLocal
