import Flows.Billiards3D.ExchangeDensity.FiniteExchange

/-! # The common domain and its bilateral interpretation -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

def allDepths (o : Label T) (e t α k : ℝ) : Set (X × X) :=
  ⋂ n : ℕ, ⋂ (_ : 0 < n), pairDomain o n e t α k

theorem allDepths_meas (hT : T.FiniteHorizon) :
    MeasurableSet (allDepths o e t α k) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => pairDomain_measurable hT

theorem allDepths_iff {p : X × X} :
    p ∈ allDepths o e t α k ↔ ∀ n : ℕ, 0 < n → p ∈ pairDomain o n e t α k := by
  simp only [allDepths,mem_iInter]

theorem references (hT : T.FiniteHorizon) {p : X × X} (h : p ∈ allDepths o e t α k) :
    ∃ w u : Orbit T, w.ball 0 = o ∧ u.ball 0 = o ∧ p = (midState w,midState u) := by
  have hp := allDepths_iff.mp h 1 one_pos
  obtain ⟨w,hw,ha⟩ := guardEvent_over hT hp.1.1
  obtain ⟨u,hu,hb⟩ := guardEvent_over hT hp.1.2
  exact ⟨w,u,hw,hu,Prod.ext ha.symm hb.symm⟩

def allMargins (w : Orbit T) (α k : ℝ) := ∀ i, Margins w i (k*scale α i)

theorem bilateral_guards (hw : w.ball 0 = o) (hu : u.ball 0 = o) :
    (midState w,midState u) ∈ allDepths o e t α k ↔
    e ≤ w.cosine 0 ∧ e ≤ u.cosine 0 ∧ ‖w.q 0-u.q 0‖ ≤ t ∧ ‖w.v 0-u.v 0‖ ≤ t ∧
      allMargins w α k ∧ allMargins u α k := by
  simp only [allDepths_iff,mem_pairDomain hw hu]
  constructor
  · intro H
    have g := H 1 one_pos
    have each {v z : Orbit T} (h : ∀ n : ℕ, 0 < n → PairGuards n v z e t α k) :
        allMargins v α k := by
      intro i
      have a := h (i.natAbs+1) (by omega)
      rcases lt_or_ge i 0 with l|l
      · exact a.past i ⟨by omega,l⟩
      · exact a.future i ⟨l,by omega⟩
    exact ⟨g.first,g.second,g.position,g.direction,each H,each fun n hn => (H n hn).flip⟩
  · rintro ⟨a,b,f,g,l,r⟩ n _
    exact ⟨hw.trans hu.symm,a,b,f,g,fun i _ => l i,fun i _ => l i,fun i _ => r i,fun i _ => r i⟩

theorem guards_lower {n : ℕ} {k' : ℝ} (h : PairGuards n w u e t α k) (hk : k' ≤ k) :
    PairGuards n w u e t α k' := by
  have weak {v : Orbit T} {l r : ℤ} (g : Guarded v l r α k) : Guarded v l r α k' := by
    intro i hi
    have a := g i hi
    have b := mul_le_mul_of_nonneg_right hk (scale_pos α i).le
    exact ⟨b.trans a.start,b.trans a.finish,fun z hz hz' j hj => b.trans (a.third z hz hz' j hj)⟩
  exact ⟨h.common,h.first,h.second,h.position,h.direction,weak h.past,weak h.future,
    weak h.otherPast,weak h.otherFuture⟩

theorem domain_subset (hT : T.FiniteHorizon) {k' : ℝ} (hk : k' ≤ k) {n : ℕ} (hn : 0 < n) :
    allDepths o e t α k ⊆ pairDomain o n e t α k' := by
  intro p hp
  obtain ⟨w,u,hw,hu,rfl⟩ := references hT hp
  exact (mem_pairDomain hw hu).mpr (guards_lower ((mem_pairDomain hw hu).mp
    (allDepths_iff.mp hp n hn)) hk)

end Flows.Billiards3D.Section.Polygon
end
