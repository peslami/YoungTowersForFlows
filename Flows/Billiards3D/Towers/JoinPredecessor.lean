import Flows.Billiards3D.Towers.JoinRestricted
import Flows.Billiards3D.Towers.JoinShifted
import Flows.Billiards3D.Towers.JoinRegularity

/-! # Restriction of the backward map to the support -/

open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {k : ℕ}
namespace Block
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {H : A.I × A.J → ℝ} {L : ℝ} (R : Steps S)
    [MetricSpace A.I] [BorelSpace A.I] [SecondCountableTopology A.I]

omit [BorelSpace A.I] in
/-- Retained ae. -/
theorem retained_ae : ∀ᵐ p ∂A.mass, p.1 ∈ A.first.support :=
  ae_of_ae_map measurable_fst.aemeasurable (show ∀ᵐ x ∂A.first, x ∈ A.first.support from
    Measure.support_mem_ae)

omit [BorelSpace A.I] in
/-- Full pasts with a predecessor on the whole support.
Continuity in the future variable extends membership from almost every future. -/
theorem full_predecessor (hT : T.FiniteHorizon) (h₁ : A.Q1 H L) (hL : 0 < L)
    (h₃ : A.Spaced k) (hc : ∀ y, (∀ x, 1 ≤ A.hit R.prev (x,y)) →
      Continuous (fun x => (A.revisit R.prev (x,y)).1)) :
    ∃ D : Set A.J, MeasurableSet D ∧ (∀ᵐ y ∂A.second, y ∈ D) ∧
      ∀ y ∈ D, (∀ x, 1 ≤ A.hit R.prev (x,y)) ∧
        ∀ x ∈ A.first.support, (A.revisit R.prev (x,y)).1 ∈ A.first.support := by
  have hp := (A.revisit_preserves hT R.prev_mass).quasiMeasurePreserving.ae A.retained_ae
  obtain ⟨D,hd,hd',hh⟩ := A.full_pasts h₁ hL ((A.hit_positive hT R.prev_mass).and hp)
  refine ⟨D,hd,hd',fun y hy => ?_⟩
  have : NeZero A.first := ⟨fun h => by
    have hi := h₁.2.2.1
    rw [h,FunLike.coe_zero,Pi.zero_apply] at hi
    exact zero_ne_one hi⟩
  obtain ⟨u,hu,_⟩ := (hh y hy).exists
  have ht (x : A.I) : 1 ≤ A.hit R.prev (x,y) :=
    hu.trans_eq (A.common_past R h₃ y u x).1
  exact ⟨ht,fun x hx => Measure.support_subset_of_isClosed
    (Measure.isClosed_support.preimage (hc y ht)) ((hh y hy).mono fun _ h => h.2) hx⟩

end Block

namespace Coded
open Motion
variable {hT : T.FiniteHorizon} {z : Orbit T} {β C lam γ L : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam) (R : Steps (periodic hT))

/-- Contraction on each past with a previous visit. -/
theorem backward_lip (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H L) (h₃ : p.block.Spaced k) (hk : 1 ≤ k)
    (u : p.block.I) (y : p.block.J) (hh : ∀ x, 1 ≤ p.block.hit R.prev (x,y)) :
    letI := p.futureMetric hγ
    ∀ x x', dist (p.block.revisit R.prev (x,y)).1 (p.block.revisit R.prev (x',y)).1 ≤
      exp (-γ*k)*dist x x' := by
  let := p.futureMetric hγ
  refine (p.previous_contraction hγ h₁ h₃ hk id (fun _ _ => rfl) y
    (fun x => (p.block.revisit R.prev (x,y)).1) (Or.inr ⟨(p.block.revisit R.prev (u,y)).2,_,hh u,?_⟩)).2.2
  intro x
  obtain ⟨hn,he⟩ := p.block.common_past R h₃ y u x
  rw [hn,he]
  exact p.block.previous_return R (x,y)

end Coded
end Flows.Billiards3D.Section
