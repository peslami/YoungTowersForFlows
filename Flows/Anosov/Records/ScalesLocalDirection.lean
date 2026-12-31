module

public import Flows.Anosov.Records.RecordsSmallAtlas

/-! # Directional estimates from local measures -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {L r : ℝ}

/-- Local measure data.
Require product coordinates and length comparisons on small boxes. -/
def LocalData (A : Flow M) (μ ν σ : Measure M) :=
  ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target →
    ∃ c > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < c →
      Nonempty (MeasuredBox μ U) ∧
      (∃ B : MeasuredBox ν U, LengthBounds B.ν (labels U)) ∧
      (∃ C : MeasuredBox σ U, LengthBounds C.σ (labels U))

omit [BorelSpace M] [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] in
/-- Local atlas.
Meet the width requirements in both directions simultaneously. -/
theorem local_atlas {ν σ : Measure M} (h : LocalData A μ ν σ)
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (en : Visits.Ergodic A ν)
    (hs : ∀ t, MeasurePreserving (A.act t) σ σ) (es : Visits.Ergodic A σ)
    (ρ ρ' : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b)
    (hρ' : ∀ b, A.backward.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ' b) :
    ∃ (P : Parameters A) (L : ℝ), AtlasData P μ L ∧
      ∀ U ∈ P.s, 2*U.r < ρ U.b ∧ 2*U.r < ρ' (reverseBox U.b) ∧
        2*U.r < ρ (reverseBox (reverseBox U.b)) := by
  classical
  have hall (b : Chart M) : ∃ c > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < c →
      Nonempty (MeasuredBox μ U) ∧
      (∃ B : MeasuredBox ν U, LengthBounds B.ν (labels U)) ∧
      (∃ C : MeasuredBox σ U, LengthBounds C.σ (labels U)) := by
    by_cases hb : A.Adapted b ∧ (0:Coordinates) ∈ b.target
    · exact h b hb.1 hb.2
    refine ⟨1,one_pos,?_⟩
    intro U he _
    subst b
    exact (hb ⟨U.adapted,U.outer (Metric.mem_closedBall_self (by linarith [U.pos]))⟩).elim
  choose c hc hd using hall
  let f := fun b => min (c b) (min (ρ b) (min (ρ' (reverseBox b))
    (ρ (reverseBox (reverseBox b)))))
  have hz (b : Chart M) (hb : (0:Coordinates) ∈ b.target) :
      (0:Coordinates) ∈ (reverseBox b).target :=
    ⟨mem_univ _,by change reverseLabels.symm 0 ∈ b.target; rwa [map_zero]⟩
  have hf (b : Chart M) (hb : A.Adapted b) (ho : (0:Coordinates) ∈ b.target) : 0 < f b := by
    have hb' := reverse_adapted hb
    have hb'' := reverse_adapted hb'
    rw [twice_backward] at hb''
    exact lt_min (hc b) (lt_min (hρ b hb ho) (lt_min (hρ' _ hb' (hz _ ho))
      (hρ _ hb'' (hz _ (hz _ ho)))))
  obtain ⟨P,_,t,L,hL,ht,hb,ht',hw,_,hu,hD⟩ := exchanged_cover_within A f hf
  have hh (U) (hU : U ∈ P.s) := hd U.b U rfl ((hu U hU).trans_le (min_le_left _ _))
  refine ⟨P,L,⟨hL,?_,hw,hD,fun U hU => (hh U hU).1,
    ⟨σ,hs,es,fun U hU => (hh U hU).2.2⟩,⟨ν,hn,en,fun U hU => (hh U hU).2.1⟩⟩,?_⟩
  · intro p
    obtain ⟨U,hU,hp⟩ := ht' p
    exact ⟨U,ht hU,hb U hU,hp⟩
  intro U hU
  simpa only [lt_min_iff] using (hu U hU).trans_le (min_le_right _ _)

/-- Direction from local data.
Choose the direction after constructing the measured atlas. -/
theorem local_direction {ν σ : Measure M} (h : LocalData A μ ν σ)
    (hn : ∀ t, MeasurePreserving (A.act t) ν ν) (en : Visits.Ergodic A ν)
    (hs : ∀ t, MeasurePreserving (A.act t) σ σ) (es : Visits.Ergodic A σ)
    (ρ ρ' : Chart M → ℝ)
    (hρ : ∀ b, A.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ b)
    (hρ' : ∀ b, A.backward.Adapted b → (0:Coordinates) ∈ b.target → 0 < ρ' b)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hr : 0 < r) (hj : ¬ A.JointlyIntegrable) :
    ∃ L > 0, Directional μ v L r ρ ∨ Directional μ (reverse_reference v) L r ρ' := by
  obtain ⟨P,L,d,hu⟩ := local_atlas h hn en hs es ρ ρ' hρ hρ'
  exact ⟨L,d.pos,directional d ρ ρ' hu hp he hμ v hd hr hj⟩

end Flows.Anosov.Scales
