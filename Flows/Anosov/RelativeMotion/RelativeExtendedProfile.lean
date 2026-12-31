module

public import Flows.Anosov.RelativeMotion.RelativeNearbyTest
public import Flows.Anosov.RelativeMotion.RelativeStopped

/-! # Extending relative profiles -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {T : Chain A}
    {x y l : ℝ} {I I' J : Set ℝ} {W W' : ℝ → ℝ → ℝ}

/-- Agreement on a stopped chain.
Use uniqueness of the uniform limit. -/
theorem Stops.agree (hs : Stops P U T x J l)
    (h : Limit P.s U I J y P.r P.D P.B P.q W) (hx : x ∈ I)
    (h' : Limit P.s U I' J y P.r P.D P.B P.q W') (hx' : x ∈ I') :
    EqOn (W x) (W' x) J := by
  have ht (m : ℕ) : ∃ n ≥ m, ∃ R : Slice U n P.r,
      R.Tracks P.s (T.cut n) ∧ x ∈ R.I ∧ J ⊆ R.J := by
    obtain ⟨v,n,hn,R,hR,hi,hj,_⟩ := (hs m).exists
    exact ⟨n,hn.le,R,hR,hi.ge left_mem_uIcc,hj.ge⟩
  choose n hn R hR hi hj using ht
  have hv := h.converges P.positive P.decay hx hn R (fun i => T.cut (n i)) hR hi hj
  have hu := h'.converges P.positive P.decay hx' hn R (fun i => T.cut (n i)) hR hi hj
  intro z hz
  exact tendsto_nhds_unique (hv.tendsto_at hz) (hu.tendsto_at hz)

/-- Replacement.
Keep the values unchanged on the stable interval. -/
theorem Limit.replace (h : Limit P.s U I J y P.r P.D P.B P.q W) (hy : y ∈ J)
    (he : ∀ z ∈ I, EqOn (W' z) (W z) J) :
    Limit P.s U I J y P.r P.D P.B P.q W' := by
  constructor
  · intro u hu ε hε
    filter_upwards [h.uniform u hu ε hε,self_mem_nhdsWithin] with v hv hi t ht
    rw [he u hu ht,he v hi ht]
    exact hv t ht
  · exact fun u hu => (h.continuous u hu).congr (he u hu)
  · exact fun u hu => (he u hu hy).trans (h.unit u hu)
  · intro u hu t ht
    rw [he u hu ht]
    exact h.range u hu t ht
  intro u hu n R S hS hi hj i hi' t ht
  rw [he u hu ht]
  exact h.finite u hu n R S hS hi hj i hi' t ht

/-- Extension to inner labels.
Preserve the entire profile at the specified point. -/
theorem Stops.extend_profile (hs : Stops P U T x J l)
    (h : Limit P.s U I J y P.r P.D P.B P.q W) (hx : x ∈ I)
    (hu : U ∈ P.s) (hj : J ⊆ ball (0:ℝ) U.r) (ho : OrdConnected J)
    (hy : y ∈ J) (hx' : x ∈ ball (0:ℝ) U.r) :
    ∃ W', Limit P.s U (ball (0:ℝ) U.r) J y P.r P.D P.B P.q W' ∧ W' x = W x := by
  obtain ⟨F,hF⟩ := (P.limits U hu _ (Subset.refl _) J hj ho y hy).1
  refine ⟨fun u => if u = x then W x else F u,hF.replace hy ?_,by simp⟩
  intro u _
  by_cases hux : u = x
  · subst u
    simpa using hs.agree h hx hF hx'
  intro z _
  simp [hux]

end Flows.Anosov.Relative
