module

public import Flows.Anosov.Passages.PassageComparison

/-! # Observations on each initial segment -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {n i : ℕ}

section
open Itinerary
variable (S : Itinerary A n)

/-- Initial point.
Read membership in the first box at time zero. -/
theorem Itinerary.start (hp : S.follows p) : p ∈ (S.W 0).outerBox := by
  simpa only [Nat.cast_zero,A.zero] using hp.1 0 (Nat.zero_le _)

/-- Coordinates at intermediate times.
Evaluate the iterated coordinate identity at the starting point. -/
theorem Itinerary.read (hp : S.follows p) (hi : i ≤ n) :
    ((S.W i).b (A.act i p)).1 =
      (coord S.f i ((S.W 0).b p).1.1,coord S.g i ((S.W 0).b p).1.2) := by
  simpa only [flight,Function.comp_apply,(S.W 0).b.left_inv (S.start hp).1] using
    (S.iterate hp hi).self_of_nhds

/-- Integral comparison at each step.
Use a common itinerary and the intermediate corner to apply both links. -/
theorem Itinerary.integral (A : Flow M) {f : M → ℝ} {η H : ℝ}
    (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) :
    ∃ B : ℝ, ∀ n (S : Itinerary A n), ∀ i ≤ n, ∀ p q z : M,
      S.follows p → S.follows q → S.follows z →
      ((S.W 0).b p).1.1 = ((S.W 0).b z).1.1 →
      ((S.W 0).b q).1.2 = ((S.W 0).b z).1.2 →
      |(∫ t in (0:ℝ)..(i:ℝ), f (A.act t p)) -
        (∫ t in (0:ℝ)..(i:ℝ), f (A.act t q))| ≤ B := by
  obtain ⟨B,h⟩ := rectangle A hf he 3
  refine ⟨B,?_⟩
  intro n S i hi p q z hp hq hz hx hy
  apply h i (Nat.cast_nonneg _)
  refine ⟨z,(S.W 0).stable (S.start hp) (S.start hz) hx.symm,?_⟩
  apply (S.W i).unstable (hz.1 i hi) (hq.1 i hi)
  rw [S.read hq hi,S.read hz hi,hy]

end
end Flows.Anosov.Passage
