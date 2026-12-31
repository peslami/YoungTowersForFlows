module

public import Flows.Anosov.Visits.VisitsPatchMass

/-! # Families of normalized terminal arcs -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} (R : Heights A b)

variable [MeasurableSpace M] {ν σ : Measure ℝ} {c : ℝ}
    {K : Set Coordinates}

/-- Terminal family.
Fix the compact set and upper and lower scales before selecting the arc. -/
def TerminalFamily (ν : Measure ℝ) (K : Set Coordinates) (δ l : ℝ) (ξ : Measure M) :=
  ∃ z ∈ K, ∃ Q ⊆ R.I, MeasurableSet Q ∧ Q ⊆ ball z.1.1 δ ∧
    (∃ a b, Ioo a b ⊆ Q ∧ l ≤ b-a) ∧
    ξ = arcMeasure ν Q (fun x => strong R ((x,z.1.2),z.2 - R.u z.1.1 z.1.2))

/-- Finite collection of terminal neighborhoods.
Choose the upper radius independently of the lower width. -/
theorem terminal_families [IsFiniteMeasure ν] (μ : Measure M)
    (hi : IsCompact R.I) (hj : IsCompact R.J) (hi' : (interior R.I).Nonempty)
    (hj' : (interior R.J).Nonempty) (hν : IntervalBounds ν R.I)
    (hσ : IntervalBounds σ R.J) (hc : 0 < c) (hk : IsCompact K)
    (ht : K ⊆ b.target) (hl : MapsTo Prod.fst K (R.I ×ˢ R.J)) :
    ∃ s : Finset (Patch R), ∃ δ > 0, ∀ l > 0, ∃ L : Patch R → ℝ,
      (∀ P, 0 < L P) ∧ ∀ ξ, TerminalFamily R ν K δ l ξ →
        ∃ P ∈ s, Family μ R P.N ν σ c (L P) ξ := by
  obtain ⟨s,δ,hd,h⟩ := terminal_patches R (hi.prod hj) hk ht hl
  refine ⟨s,δ,hd,?_⟩
  intro l hp
  obtain ⟨k,hk',hm⟩ := terminal_mass hν hi R.first hi' hp
  choose L hL h' using fun P => patch_family R μ ν P hσ hj' hc hk'
  refine ⟨L,hL,?_⟩
  rintro _ ⟨z,hz,Q,hq,hQ,hδ,⟨a,b,hab,hb⟩,rfl⟩
  obtain ⟨P,hP,hs⟩ := h z hz
  refine ⟨P,hP,h' P Q hq hQ (hm Q hq a b hab hb) _ (hl hz).2 _ ?_
    ((nonempty_Ioo.mpr (sub_pos.mp (hp.trans_le hb))).mono hab)⟩
  intro x hx
  apply hs
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
  simpa only [shiftHeight,Pi.neg_apply,Function.uncurry,sub_eq_add_neg,
    dist_self,max_lt_iff] using And.intro (And.intro (mem_ball.mp (hδ hx)) hd) hd

end Flows.Anosov.Visits
