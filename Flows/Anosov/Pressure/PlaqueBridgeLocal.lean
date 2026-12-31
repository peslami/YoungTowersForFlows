module

public import Flows.Anosov.Pressure.PlaqueBridgePull

/-! # Lower comparison of local sums from topological mixing -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}

/-- Two equal transition intervals.
The initial interval supplies a passage to the chosen center. The
terminal interval restores separation. Both have the same duration,
chosen independently of the length of the prescribed segment. -/
theorem late_local_sums (hm : A.TopMixing) (ha : 0 < a) (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (hf : HolderControl φ α K) (hα : 0 < α) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∀ᶠ s : ℝ in atTop, ∃ c : ℝ,
      0 ≤ s+s ∧ exp (-a*(s+s)) ≤ 1/2 ∧ 0 < c ∧ LocalSums C φ r (s+s) c := by
  obtain ⟨δ,hd,h⟩ := transfer_sums hu hc ha hf hα
  refine ⟨δ,hd,?_⟩
  intro r hr
  have hr' := hr.1
  obtain ⟨η,R,B,hη,_,hg⟩ := h r hr
  have he : Tendsto (fun s : ℝ => exp (-a*s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hR := (he.mul_const R).eventually_lt_const (show 0*R < r/16 by rw [zero_mul]; positivity)
  have hp := uniform_passage hm (show 0 < r/16 by positivity) hη
  filter_upwards [eventually_ge_atTop (0:ℝ),he.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num),hR,hp] with s hs he' hR' hp'
  have hl : exp (-a*(s+s)) ≤ 1/2 := (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right hs) (neg_nonpos.mpr ha.le))).trans he'.le
  refine ⟨exp (-K*s) * exp (-B-K*s) / 2, add_nonneg hs hs,hl,by positivity,?_⟩
  intro D hD p n _
  obtain ⟨G,hG,u,F,hF,hsep,hb⟩ := half_partition ⟨D,hD⟩ hu ha (hf.continuous hα)
    hr' (Nat.cast_nonneg n)
  obtain ⟨q,hq,hq'⟩ := hp' D (hu D hD) p (G.point u)
  obtain ⟨E,hE,e,he₁,he₂⟩ := hc D hD s
  have h₁ : dist (G.point u) (E.point (e q)) < η := by rwa [he₁,dist_comm]
  obtain ⟨H,hH,hh,hh'⟩ := hg s hs he'.le G hG E hE u (e q) h₁ n F hF hsep
  obtain ⟨I,hI,hsep',hh''⟩ := pull_sum hf hα hs hR'.le he₁ he₂ hq hH hh
  rw [← add_assoc]
  refine ⟨I,hI,hsep',?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh' (exp_pos _).le).trans hh'')
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_pos (exp_pos (-K*s)) (exp_pos (-B-K*s))).le
  convert h₂ using 1 <;> ring

/-- Local sums at all sufficiently small radii.
Fix one common additional time before choosing any center, line
or positive integer duration. -/
theorem local_sums (hm : A.TopMixing) (ha : 0 < a) (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (hf : HolderControl φ α K) (hα : 0 < α) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∃ t c : ℝ,
      0 ≤ t ∧ exp (-a*t) ≤ 1/2 ∧ 0 < c ∧ LocalSums C φ r t c := by
  obtain ⟨δ,hd,h⟩ := late_local_sums hm ha hu hc hf hα
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨s,hs⟩ := (h r hr).exists
  exact ⟨s+s,hs⟩

end Flows.Anosov.Flow.LeafDistance
