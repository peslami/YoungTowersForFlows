module

public import Flows.Anosov.RelativeMotion.RelativeExpansion

/-! # Projected relative derivative in interval norm -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- Derivative from a common sequence of disks.
Allow bounded time shifts and a common short stable interval. -/
theorem Parameters.derivative (P : Parameters A) (h : Reference A V) (H : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ U ∈ P.s, ∀ x ∈ ball (0:ℝ) U.r,
    ∀ y ∈ ball (0:ℝ) U.r, ∃ T : Chain A,
    ∀ a b : ℝ, a < b → Icc a b ⊆ ball (0:ℝ) U.r → y ∈ Icc a b → Icc a b ⊆ ball y δ →
    ∀ I : Set ℝ, x ∈ I → ∀ W, Limit P.s U I (Icc a b) y P.r P.D P.B P.q W →
    ∀ τ : ℝ, |τ| ≤ H →
    let j := fun i : ℕ => h.jac i (A.act τ (disk U.b (x,y)))
    let w := W x
    let L := T.linearPart U w x y
    let F := fun v => (A.coefficients U.b).time x (x+v)
    (∀ i : ℕ, ∀ z ∈ Icc a b, |T.adjusted w y i x z| ≤ K * P.q^i * j i) ∧
    (Summable (fun i => P.q^i * j i) →
      PowerLimit (Icc a b) P.α (fun v z t => (F v z t -
        ell w z t * (vertical U (x+v) y - vertical U x y)) / v) L ∧
      PowerLimit (Icc a b) P.α (fun v z t => project w a b (F v) z t / v)
        (project w a b L)) := by
  obtain ⟨G,_,hg⟩ := P.at_reference h H
  obtain ⟨δ,l,hδ,_,hs⟩ := P.stopped
  refine ⟨P.termBound G,δ,zero_lt_one.trans_le (le_max_right _ _),hδ,?_⟩
  intro U hU x hx y hy
  obtain ⟨T,hT⟩ := hs U hU x hx y hy
  refine ⟨T,?_⟩
  intro a b hab hj hy' hr I hi W hw τ hτ j w L F
  have hw' := hw.weight ordConnected_Icc hi
  have hd : ChainData P U T x y (Icc a b) w j G l :=
    ⟨hT _ hj hy' hr,hy',isCompact_Icc,hw'.continuous,
      fun n R => hg U I _ y W hw hy' x hi τ hτ n R (T.cut n)⟩
  constructor
  · intro i z hz
    rw [mul_assoc,← Real.norm_eq_abs]
    exact hd.term_bound i z hz
  intro hsum
  have he := hd.expansion hsum hU hx (hj.trans (inner_labels U)) hw'
  exact ⟨he,PowerLimit.projected (F := F) (c := fun v => vertical U (x+v) y - vertical U x y)
    he hw' hab P.interval (P.smaller.trans P.unit).le⟩

end Flows.Anosov.Relative
