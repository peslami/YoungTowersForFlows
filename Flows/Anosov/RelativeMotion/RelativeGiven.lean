module

public import Flows.Anosov.RelativeMotion.RelativeReslice

/-! # Approach to a witness -/

@[expose] public section
open Set Real Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {V : Volume M}

/-- Given passage.
Record a tracked passage and a label satisfying the growth bound. -/
structure Given (P : Parameters A) (U : Box A) (h : Reference A V)
    (I J : Set ℝ) (y l B δ H : ℝ) where
  n : ℕ
  R : Slice U n P.r
  S : Itinerary A n
  tracks : R.Tracks P.s S
  interval : OrdConnected R.I
  a : ℝ
  b : ℝ
  reached : Reached (P := P) R S a b l
  inner : Icc a b ⊆ ball (0:ℝ) U.r
  stable : J ⊆ R.J
  u : ℝ
  inside : u ∈ Icc a b
  domain : u ∈ I
  τ : ℝ
  shift : |τ| ≤ H
  growth : ∀ i : ℕ, i ≤ n → h.jac i (A.act τ (disk U.b (u,y))) ≤ B * exp (2*δ*i)

section

/-- Approach filter.
Let both endpoints approach the witness independently. -/
def Given.near (P : Parameters A) (U : Box A) (h : Reference A V)
    (I J : Set ℝ) (y l B δ H x : ℝ) : Filter (Given P U h I J y l B δ H) :=
  comap (fun Q => (Q.a,Q.b)) (𝓝 (x,x))

variable {P : Parameters A} {U : Box A} {h : Reference A V} {I J : Set ℝ}
    {x y l l' B δ H d : ℝ} {T : Chain A}

open Given
local notation "𝓕" => near P U h I J y l B δ H x

/-- Neighborhoods of the witness.
Require the entire initial interval to lie in one ball. -/
theorem Given.eventually_iff {p : Given P U h I J y l B δ H → Prop} :
    (∀ᶠ Q in 𝓕, p Q) ↔ ∃ d > 0, ∀ Q, Icc Q.a Q.b ⊆ ball x d → p Q := by
  rw [near,eventually_comap,Metric.eventually_nhds_iff_ball]
  constructor
  · rintro ⟨d,hd,hd'⟩
    refine ⟨d,hd,fun Q hQ => hd' (Q.a,Q.b) ?_ Q rfl⟩
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (hQ (left_mem_Icc.mpr Q.reached.order.le))
      (hQ (right_mem_Icc.mpr Q.reached.order.le))
  rintro ⟨d,hd,hd'⟩
  refine ⟨d,hd,?_⟩
  intro p hp Q he
  subst p
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  exact hd' Q ((convex_iff_ordConnected.mp (convex_ball _ _)).out hp.1 hp.2)

/-- Convergence of the label.
Use inclusion in the initial interval. -/
theorem Given.label : Tendsto (fun Q => Q.u) 𝓕 (𝓝[I] x) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr ?_,Eventually.of_forall (fun Q => Q.domain)⟩
  exact fun d hd => eventually_iff.mpr ⟨d,hd,fun Q hQ => hQ Q.inside⟩

/-- Vanishing width.
Control the distance between the two endpoints. -/
theorem Given.small (hd : 0 < d) :
    ∀ᶠ Q in 𝓕, Q.a ∈ ball x d ∧ Q.b-Q.a < d := by
  refine eventually_iff.mpr ⟨d/2,half_pos hd,?_⟩
  intro Q hQ
  have ha := hQ (left_mem_Icc.mpr Q.reached.order.le)
  have hb := hQ (right_mem_Icc.mpr Q.reached.order.le)
  refine ⟨ball_subset_ball (half_lt_self hd).le ha,?_⟩
  rw [mem_ball,Real.dist_eq,abs_lt] at ha hb
  linarith

/-- Divergence of passage lengths.
Use the common initial segment of the shorter passage. -/
theorem Given.long (hs : Nearby P U T x J l l') :
    Tendsto (fun Q => Q.n) 𝓕 atTop := by
  apply Filter.tendsto_atTop.mpr
  intro m
  obtain ⟨e,he,he'⟩ := hs m
  filter_upwards [small (P := P) (U := U) (h := h) (I := I) (J := J)
    (y := y) (l := l) (B := B) (δ := δ) (H := H) (x := x) he] with Q hQ
  obtain ⟨k,hk,hk',_⟩ :=
    he' _ hQ.1 _ hQ.2 Q.inner _ Q.R Q.S Q.tracks Q.reached Q.stable
  exact hk.le.trans hk'

end
end Flows.Anosov.Relative
