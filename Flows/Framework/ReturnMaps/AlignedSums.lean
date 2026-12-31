module

public import Flows.Framework.Sections.SectionReturn

/-! # Lower bounds for both clocks over several returns

At the intermediate returns the corrections cancel in consecutive
pairs. Only the two endpoint displacements remain, independently of
the number of section steps in each return.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {X Y M ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    {ψ : BorelFlow M}
variable {D : RectangleReturn ψ X Y ι}
open Tower

/-- Telescoping clock. The correction for an arbitrary
number of returns is the terminal value minus the initial value. -/
theorem RectangleReturn.sum_adjusted (D : RectangleReturn ψ X Y ι)
    (a : X × Y → ℝ) (p : X × Y) (k : ℕ) :
    elapsed D.R (D.adjusted a) k p = elapsed D.R D.t k p + a (D.R^[k] p) - a p := by
  induction k generalizing p with
  | zero => simp [elapsed]
  | succ k ih =>
    rw [elapsed,elapsed,ih,iterate_succ_apply,RectangleReturn.adjusted]
    ring

/-- Endpoint loss. The lower bound for the original
return is only used along the finite segment. -/
theorem RectangleReturn.sum_lower (D : RectangleReturn ψ X Y ι)
    {a : X × Y → ℝ} {L c : ℝ} (ha : ∀ p, |a p| ≤ L) (p : X × Y) (k : ℕ)
    (ht : ∀ j < k, c ≤ D.t (D.R^[j] p)) :
    k*c - 2*L ≤ elapsed D.R (D.adjusted a) k p := by
  have he : k*c ≤ elapsed D.R D.t k p := by
    rw [elapsed_eq]
    simpa using Finset.sum_le_sum (s := Finset.range k) (f := fun _ => c)
      (g := fun j => D.t (D.R^[j] p)) (fun j hj => ht j (Finset.mem_range.mp hj))
  rw [D.sum_adjusted]
  linarith only [he,(abs_le.mp (ha (D.R^[k] p))).1,(abs_le.mp (ha p)).2]

namespace Alignment
variable (H : Alignment D)

/-- Two sums. At each departure use the given strip
index for the unstable clock and the current future for the stable
clock. -/
theorem sums (p : X × Y) (k : ℕ) (i : ℕ → ι)
    (hi : ∀ j < k, (D.R^[j] p).1 ∈ D.strip (i j)) :
    (∑ j ∈ Finset.range k, H.timeS (D.R^[j] p).1) = elapsed D.R (D.adjusted H.A) k p ∧
    (∑ j ∈ Finset.range k, H.timeU (i j) (D.R^[j] p).2) = elapsed D.R (D.adjusted H.U) k p := by
  rw [elapsed_eq,elapsed_eq]
  exact ⟨Finset.sum_congr rfl fun j hj =>
    (H.formulas (i j) _ (hi j (Finset.mem_range.mp hj)) _).1,
    Finset.sum_congr rfl fun j hj =>
    (H.formulas (i j) _ (hi j (Finset.mem_range.mp hj)) _).2⟩

/-- Lower bounds for iterated returns. One constant
bounds the endpoint loss for both choices of origin. -/
theorem iterated_lower {S : Type*} [MeasurableSpace S] {P : SectionMap ψ S}
    (G : ReturnChart P X Y ι) (H : Alignment G.rectangle)
    {c : ℝ} (hc : 0 < c) (ht : ∀ z, c ≤ P.τ z) (p : X × Y) (k : ℕ) (i : ℕ → ι)
    (hi : ∀ j < k, (G.rectangle.R^[j] p).1 ∈ G.strip (i j)) :
    let L := 2*(H.K+|H.offset|)
    k*c-L ≤ (∑ j ∈ Finset.range k, H.timeS (G.rectangle.R^[j] p).1) ∧
    k*c-L ≤ (∑ j ∈ Finset.range k, H.timeU (i j) (G.rectangle.R^[j] p).2) := by
  have he (j : ℕ) (hj : j < k) : c ≤ G.rectangle.t (G.rectangle.R^[j] p) :=
    G.time_lower hc ht (i j) _ (hi j hj) _
  obtain ⟨hs,hu⟩ := H.sums p k i hi
  dsimp only
  rw [hs,hu]
  exact ⟨G.rectangle.sum_lower (fun z => (H.bounds z).1.trans
    (le_add_of_nonneg_right (abs_nonneg _))) p k he,
    G.rectangle.sum_lower (fun z => (H.bounds z).2.1) p k he⟩

end Alignment
end Flows.Framework
