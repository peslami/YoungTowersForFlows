module

public import Flows.Framework.ReturnMaps.MapShift
public import Flows.Framework.ReturnMaps.AlignedSums

/-! # Clock estimates on the symbolic rectangle

A positive lower bound on the original roof gives linear growth
of both clocks over consecutive returns. An upper bound controls
the signed stable time in terms of the number of section steps.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}
variable [Countable ι] [MeasurableSingletonClass ι] (H : Alignment D.rectangle)
    {c L : ℝ}

/-- Time between section hits. Each strip has
positive integer length. -/
theorem time_lower (D : MapSection P X ι) (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p)
    (p : X × (ℕ → ι)) : c ≤ D.rectangle.t p := by
  change c ≤ elapsed P.f P.τ (D.length (D.label p.1)) (D.point p)
  rw [elapsed_eq]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => ht (P.f^[j] (D.point p)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_mul_of_one_le_left hc.le (by exact_mod_cast D.positive _)

/-- Linear growth of both clocks. The endpoint
correction stays bounded independently of the number of returns. -/
theorem clock_lower (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p)
    (p : X × (ℕ → ι)) (k : ℕ) :
    k*c - 2*H.K ≤ elapsed D.F H.timeS k p.1 ∧
    k*c - 2*(H.K + |H.offset|) ≤
      elapsed D.rectangle.R (fun z => H.timeU (D.label z.1) z.2) k p := by
  have he (j : ℕ) (_ : j < k) := D.time_lower hc ht (D.rectangle.R^[j] p)
  have hs (a : X × (ℕ → ι)) : H.timeS a.1 = D.rectangle.adjusted H.A a :=
    (H.formulas (D.label a.1) a.1 rfl a.2).1
  have hu : (fun z : X × (ℕ → ι) => H.timeU (D.label z.1) z.2) =
      D.rectangle.adjusted H.U := funext fun z => (H.formulas (D.label z.1) z.1 rfl z.2).2
  have hw : elapsed D.F H.timeS k p.1 = elapsed D.rectangle.R (D.rectangle.adjusted H.A) k p := by
    clear he
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [elapsed,elapsed,hs p]
      exact congrArg (_ + ·) (ih (D.rectangle.R p))
  rw [hu,hw]
  exact ⟨D.rectangle.sum_lower (fun z => (H.bounds z).1) p k he,
    D.rectangle.sum_lower (fun z => (H.bounds z).2.1) p k he⟩

/-- Stable time bound. The number of section steps
controls the entire signed time up to two endpoint corrections. -/
theorem stable_upper (ht : ∀ p, |P.τ p| ≤ L) (x : X) :
    |H.timeS x| ≤ D.length (D.label x) * L + 2*H.K := by
  let p := (x,H.y₀)
  have he : |D.rectangle.t p| ≤ D.length (D.label x) * L := by
    change |elapsed P.f P.τ (D.length (D.label x)) (D.point p)| ≤ _
    rw [elapsed_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range (D.length (D.label x)))
      (fun j _ => ht (P.f^[j] (D.point p)))
  change |D.rectangle.t p + H.A (D.rectangle.R p) - H.A p| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [he,(H.bounds (D.rectangle.R p)).1,(H.bounds p).1]

end MapSection
end Flows.Framework
