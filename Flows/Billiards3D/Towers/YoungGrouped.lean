import Flows.Billiards3D.Towers.YoungLower
import Flows.Framework.Towers.GroupedTimes

/-! # Grouped Young structures on the supported billiard rectangle -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Tower Filter Past
namespace Branches
variable [MetricSpace A.J] (P : Branches A (periodicSteps hT) ι γ k)
    [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Identification with the grouped billiard data.
The rectangle formula uses the original stable clock, including its sign. -/
def Realized (u : A.I) (v : A.J) (U : ℝ) (H : A.I × A.J → ℝ) (m : ℕ) : Prop :=
  let B := P.data u v U
  let μ := Support.core A.first
  ∃ Y : YoungStructure (flow hT) A.first.support A.J (Fin m → ι),
    Y.ExponentialTail ∧ Y.B = B.block P.F m ∧ Y.b = A.base v ∧ Y.u = A.source u U ∧
    Y.F = P.F^[m] ∧ Y.A = blockStrip P.F P.strip m ∧ Y.ν = μ ∧ Y.ζ = 1 ∧
    Y.q = blockWeight B (RectangleLaw.weight B A.second (H ∘ A.includePair)) m ∧
    0 < (∫ x, B.timeS x ∂μ) ∧
    ∀ V : Y.Realization, MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m (A.retained H) ∧
      ∀ (g : Phase T → ℝ) (L : ℝ), Measurable g → (∀ p, |g p| ≤ L) →
        (∫ x, g x ∂V.phaseMeasure) =
          (∫ x, B.timeS x ∂μ)⁻¹ *
            ∫ p, (flow hT).segment g (A.base v p) (B.timeS p.1) ∂A.retained H

variable [BorelSpace A.I] [SecondCountableTopology A.I] {H : A.I × A.J → ℝ} {L c W J O : ℝ}

set_option maxHeartbeats 800000 in
/-- Assembly for every sufficiently long return word.
The positive lower bound concerns the grouped clocks only. -/
theorem assemble (hγ : 0 < γ) (h₁ : A.Q1 H K) (hK : 0 < K)
    (h₂ : A.Q2 δ L) (h₃ : A.Spaced k) (u : A.first.support) (v : A.J) (U : ℝ)
    (hx : BorelCoordinate A.first.support) (hy : BorelCoordinate A.J)
    (hJ : 0 ≤ J) (hd : ∀ x x' y, |H (x,y) - H (x',y)| ≤ J * dist x x')
    (hb : ∃ C, ∀ x y, |(P.data u.val v U).shift x y| ≤ C)
    (hr : ∀ x x' y, |(P.data u.val v U).shift x y - (P.data u.val v U).shift x' y| ≤
      O * dist x x')
    (hi : Integrable (P.data u.val v U).timeS (Support.core A.first))
    (he : ∃ r > 0, Integrable (fun x => exp (r*(P.data u.val v U).timeS x)) (Support.core A.first))
    (hc : 0 < c) (ht : ∀ E : PartialReturn A.first.support,
      TimeEstimates (flow hT) (A.base v) (A.source u.val U) E (exp (-c*E.c)) 1 W)
    (hp : ∀ᶠ m : ℕ in atTop,
      (∀ x ∈ ⋃ w, blockStrip P.F P.strip m w, 1 ≤ elapsed P.F (P.data u.val v U).timeS m x) ∧
      ∀ w : Fin m → ι, ∀ y, 1 ≤ (P.data u.val v U).wordTime (List.ofFn w) y) :
    ∀ᶠ m : ℕ in atTop, P.Realized u.val v U H m := by
  have := P.countable
  have D := P.law hT h₁ hK u v U
  have hμ := (Support.core_univ A.first).trans h₁.2.2.1
  have hν := h₁.2.2.2.1
  have hH := h₁.2.2.2.2.2.1
  obtain ⟨hf,hs⟩ := P.contract hγ
  obtain ⟨hbase,hsource⟩ := Block.origin_meas (A := A) v u.val U
  obtain ⟨hS,hU,hφ⟩ := P.clocks_meas u.val v U
  have ht' := P.clocks h₂ h₃ u.val v U
  obtain ⟨r,hr',he'⟩ := he
  filter_upwards [hp,eventually_ge_atTop 1] with m hm hm'
  have hm₀ : 0 < m := hm'
  let E : PartialReturn A.first.support :=
    ⟨P.F^[m],elapsed P.F (P.data u.val v U).timeS m,⋃ w, blockStrip P.F P.strip m w,
      1,zero_lt_one,hm.1⟩
  have hl : exp (-c*E.c) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) E.positive)
  have hd' (x x' : A.first.support) (y : A.J) :
      |H (x.val,y) - H (x'.val,y)| ≤ J * dist x x' ^ (1:ℝ) := by
    rw [Real.rpow_one]
    exact hd _ _ _
  have hr₀ (x x' : A.first.support) (y : A.J) :
      |(P.data u.val v U).shift x y - (P.data u.val v U).shift x' y| ≤
        O * dist x x' ^ (1:ℝ) := by rw [Real.rpow_one]; exact hr _ _ _
  obtain ⟨Y,hB,hb',hu,hF,hA,hν',hζ,hq,hm'',hV⟩ :=
    D.young hx hy hμ hν (Support.open_pos A.first) (fun p => (hH _).2)
      (inv_pos.mpr hK) (fun p => (hH _).1) hJ hd' (exp_pos (-γ))
      (exp_lt_one_iff.mpr (neg_neg_of_pos hγ)) zero_lt_one le_rfl hf hs hbase hsource
      hφ hb hr₀ (P.origin u.val v U) hS hU
      (fun i x h y => (ht' i x h y).1) (fun i x h y => (ht' i x h y).2.1)
      (fun i x h y => (ht' i x h y).2.2) hi hm₀ zero_lt_one hm.1 hm.2 (exp_pos _) hl (ht E)
  refine ⟨Y,?_,hB,hb',hu,hF,hA,hν',hζ,hq,hm'',hV⟩
  refine ⟨r/m,div_pos hr' (Nat.cast_pos.mpr hm₀),?_⟩
  rw [hB,hν']
  exact elapsed_exponential P.invariant hS hr' he' hm₀

end Branches
end Flows.Billiards3D.Section
