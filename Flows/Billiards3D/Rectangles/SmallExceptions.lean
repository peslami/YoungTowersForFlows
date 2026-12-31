import Flows.Billiards3D.Geometry.Agreement
import Flows.Billiards3D.Rectangles.SmallRates

/-! # SmallExceptions -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- The shorter depth lies inside the real window
of the metric test, including both endpoints. -/
theorem interval {c : ℝ} (hc : 0 < c) (e : ℝ) :
    Icc (-(shorter c e:ℤ)) (shorter c e:ℤ) ⊆
      {i : ℤ | |(i:ℝ)| ≤ c * depth e} := by
  have h : (shorter c e:ℝ) ≤ c * depth e := Nat.floor_le (by positivity)
  intro i hi
  refine le_trans (b := (shorter c e:ℝ)) ?_ h
  rw [abs_le]
  exact_mod_cast mem_Icc.mp hi

/-- The exceptional set gives both the membership
test and agreement with every nearby regular point, even when
the second point is exceptional. -/
theorem exceptions {c : ℝ} (h₅ : A.Q5 γ c C) (hc : 0 < c) (hγ : 0 < γ)
    (hC : 1 ≤ C) (ha : a < γ/2) (ha' : a < γ*c/2) (D : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ E : Set M, MeasurableSet E ∧
      flat S E ≤ ENNReal.ofReal (2 * e^a) ∧
      (∀ z w : regular S, z.val ∉ E → dist z.val w.val ≤ D*e →
        Agree (orbit S z) (orbit S w) (Icc (-(shorter c e:ℤ)) (shorter c e))) ∧
      ∀ z w : regular S, z.val ∉ E → w.val ∉ E → dist z.val w.val ≤ D*e →
        (z.val ∈ A.Q ↔ w.val ∈ A.Q) := by
  have hC' := zero_le_one.trans hC
  filter_upwards [self_mem_nhdsWithin,radius D,first_error hγ ha C hC',
    second_error hc hγ ha' C hC'] with e he hr h₁ h₂
  have hp : 0 < e := he
  obtain ⟨E,hE,hμ,_,hu⟩ := (h₅ (depth e)).2
  obtain ⟨F,hF,hν,hv,_⟩ := (h₅ (shorter c e)).2
  have hh (z w : regular S) (hz : z.val ∉ E ∪ F) (hd : dist z.val w.val ≤ D*e) :=
    (hu z w (fun h => hz (Or.inl h)) (hd.trans hr)).mono (interval hc e)
  refine ⟨E ∪ F,hE.union hF,?_,hh,fun z w hz hw hd =>
    hv z w (fun h => hz (Or.inr h)) (fun h => hw (Or.inr h)) (hh z w hz hd)⟩
  refine (measure_union_le E F).trans ?_
  rw [two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hμ.trans (ENNReal.ofReal_le_ofReal h₁))
    (hν.trans (ENNReal.ofReal_le_ofReal h₂))

end Flows.Billiards3D.Section.Block
