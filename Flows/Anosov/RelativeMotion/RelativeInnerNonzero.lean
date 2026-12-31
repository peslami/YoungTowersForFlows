module

public import Flows.Anosov.RelativeMotion.RelativeExtendIdentity
public import Flows.Anosov.RelativeMotion.RelativeCircuit
public import Flows.Anosov.RelativeMotion.RelativeParameters
public import Flows.Anosov.Plante.CircuitAtlas

/-! # A nonzero circuit in the inner disks -/

@[expose] public section
open Set Metric Filter
noncomputable section
namespace Flows.Anosov.Relative
open Flows.Anosov.Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {P : Parameters A}

/-- Adapted core.
Restrict the flow chart to the inner core. -/
theorem adapted_core (U : Passage.Box A) :
    A.Adapted (U.b.symm.restrOpen (ball 0 U.r) isOpen_ball).symm := by
  let b := (U.b.symm.restrOpen (ball 0 U.r) isOpen_ball).symm
  have hb := U.adapted
  have hs : b.source ⊆ U.b.source := inter_subset_left
  have ht : b.target = ball (0:Flow.Coordinates) U.r := by
    change U.b.target ∩ ball 0 U.r = _
    exact inter_eq_self_of_subset_right (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)).trans U.outer))
  refine ⟨⟨U.r,U.r,U.r,U.pos,U.pos,U.pos,?_⟩,hb.2.1.mono hs,
    hb.2.2.1.mono inter_subset_left,fun u t h => hb.2.2.2.1 u t h.1,
    fun p h => hb.2.2.2.2 p (hs h)⟩
  change b.target = _
  rw [ht]
  ext z
  simp only [mem_ball,Prod.dist_eq,max_lt_iff,Prod.fst_zero,Prod.snd_zero,
    Real.dist_eq,sub_zero,abs_lt,mem_prod,mem_Ioo]

/-- Local potential.
Construct a potential from the vanishing of all inner circuits. -/
theorem potential_core (h : (A.coefficients U.b).Closed (ball (0:ℝ) U.r) (ball (0:ℝ) U.r)) :
    ∃ F : A.Potential, U.core ⊆ F.chart.source := by
  let b := (U.b.symm.restrOpen (ball 0 U.r) isOpen_ball).symm
  have hb : A.Adapted b := adapted_core U
  let I := ball (0:ℝ) U.r
  have ho : IsOpen (I ×ˢ I) := isOpen_ball.prod isOpen_ball
  have hi : OrdConnected I := convex_iff_ordConnected.mp (convex_ball _ _)
  have hd (u) (hu : u ∈ I ×ˢ I) : (u,(0:ℝ)) ∈ b.target := by
    have hz : (u,(0:ℝ)) ∈ ball (0:Flow.Coordinates) U.r := by
      simp only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff,dist_self]
      exact ⟨hu,U.pos⟩
    exact ⟨U.outer (closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)
      (ball_subset_closedBall hz)),hz⟩
  have h' : (A.coefficients b).Closed I I := h
  obtain ⟨hc,hf⟩ := h'.primitive (hb.continuous_coefficients hd)
    hi hi ho (a := 0) (b := 0) (mem_ball_self U.pos) (mem_ball_self U.pos)
  have ha (z) (hz : z ∈ b.target) : z.1 ∈ I ×ˢ I := by
    have hh : z ∈ ball (0:Flow.Coordinates) U.r := hz.2
    simp only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] at hh
    exact hh.1
  let F : A.Potential := ⟨b,hb,I ×ˢ I,ho,ha,_,hc,hf⟩
  refine ⟨F,?_⟩
  rw [F.source]
  exact Subset.rfl

/-- Nonvanishing in the atlas.
Use the failure of joint integrability. -/
theorem Parameters.inner_nonzero (P : Parameters A) (hn : ¬ A.JointlyIntegrable) :
    ∃ U ∈ P.s, ¬ (A.coefficients U.b).Closed (ball (0:ℝ) U.r) (ball (0:ℝ) U.r) := by
  by_contra! h
  apply hn
  have he (p : M) : ∃ F : A.Potential, p ∈ F.chart.source := by
    obtain ⟨U,hU,hp⟩ := P.cover p
    obtain ⟨F,hF⟩ := potential_core (h U hU)
    exact ⟨F,hF hp⟩
  choose F hF using he
  refine ⟨fun p => (F p).chart,hF,?_,?_⟩
  · intro p t
    exact ⟨(F p).regular t,fun _ h => (F p).tangent h⟩
  intro p q u t hu hp
  exact (F p).overlap (F q) (t := t) (u := u) hu hp

end Flows.Anosov.Relative
