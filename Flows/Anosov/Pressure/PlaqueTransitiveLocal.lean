module

public import Flows.Anosov.Pressure.PlaqueTransitive
public import Flows.Anosov.Pressure.PlaqueBridgePull

/-! # Local separated sums for a transitive flow -/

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

/-- A common duration.
If the first passage takes time v, use the remaining time L+s−v
at the end. Both durations allow contraction by at least one half. -/
theorem passage_times {v L R : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hv : v ∈ Icc s L)
    (hR : 0 < R) (he : exp (-a*s) ≤ 1/2) (hb : exp (-a*s)*R ≤ r/16) :
    0 ≤ v ∧ exp (-a*v)*R ≤ r/16 ∧ 0 ≤ L+s-v ∧ exp (-a*(L+s-v)) ≤ 1/2 := by
  have hh (u : ℝ) (hu : s ≤ u) : exp (-a*u) ≤ exp (-a*s) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr ha.le))
  have hl : s ≤ L+s-v := by linarith only [hv.2]
  exact ⟨hs.trans hv.1,(mul_le_mul_of_nonneg_right (hh _ hv.1) hR.le).trans hb,
    hs.trans hl,(hh _ hl).trans he⟩

/-- Local sums with a bounded choice of passage times.
Choose the additional time before the initial line and before the
integer duration. The two losses combine into a constant independent
of the passage selected from the finite cover. -/
theorem local_sums_transitive (hm : A.Transitive) (ha : 0 < a)
    (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (hf : HolderControl φ α K) (hα : 0 < α) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∃ t c : ℝ,
      0 ≤ t ∧ exp (-a*t) ≤ 1/2 ∧ 0 < c ∧ LocalSums C φ r t c := by
  obtain ⟨δ,hd,h⟩ := transfer_sums hu hc ha hf hα
  refine ⟨δ,hd,?_⟩
  intro r hr
  have hr' := hr.1
  obtain ⟨η,R,B,hη,hR,hg⟩ := h r hr
  have he : Tendsto (fun s : ℝ => exp (-a*s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hr₁ := (he.mul_const R).eventually_lt_const (show 0*R < r/16 by rw [zero_mul]; positivity)
  obtain ⟨s,hs,he',h₁⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((he.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and hr₁)).exists
  obtain ⟨L,hL,hp⟩ := bounded_passages hm (show 0 < r/16 by positivity) hη s
  have hL' := hs.trans hL
  have hl : exp (-a*(L+s)) ≤ 1/2 := (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hL') (neg_nonpos.mpr ha.le))).trans he'.le
  refine ⟨L+s,exp (-B-K*(L+s)) / 2,add_nonneg hL' hs,hl,by positivity,?_⟩
  intro D hD p n _
  obtain ⟨G,hG,u,F,hF,hsep,hb⟩ := half_partition ⟨D,hD⟩ hu ha (hf.continuous hα)
    hr' (Nat.cast_nonneg n)
  obtain ⟨v,hv,q,hq,hq'⟩ := hp D (hu D hD) p (G.point u)
  obtain ⟨hv₀,hv₁,hw₀,hw₁⟩ := passage_times ha hs hv hR he'.le h₁.le
  obtain ⟨E,hE,e,he₁,he₂⟩ := hc D hD v
  have h₂ : dist (G.point u) (E.point (e q)) < η := by rwa [he₁,dist_comm]
  obtain ⟨H,hH,hh,hh'⟩ := hg (L+s-v) hw₀ hw₁ G hG E hE u (e q) h₂ n F hF hsep
  obtain ⟨I,hI,hsep',hh''⟩ := pull_sum hf hα hv₀ hv₁ he₁ he₂ hq hH hh
  rw [add_assoc,sub_add_cancel] at hsep' hh''
  refine ⟨I,hI,hsep',?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh' (exp_pos _).le).trans hh'')
  rw [← mul_assoc,← exp_add,show -K*v+(-B-K*(L+s-v)) = -B-K*(L+s) by ring]
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left hb (exp_pos (-B-K*(L+s))).le)

end Flows.Anosov.Flow.LeafDistance
