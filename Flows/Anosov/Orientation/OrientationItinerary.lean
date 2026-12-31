module

public import Flows.Anosov.Orientation.OrientationCode

/-! # Decoding the lifted itinerary -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double.Lifts
open Flow
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N]
    {A : Flow M} {B : Flow N} {p : Double M N}

omit [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N] in
/-- Projection of iterates.
Iterate the intertwining identity at time one. -/
theorem iterate (h : p.Lifts A B) (m : ℕ) (x : N) :
    p.proj ((B.act 1)^[m] x) = (A.act 1)^[m] (p.proj x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h,ih]

/-- Decoding of finite words.
Induct on the sheet label at each time and read the corresponding symbol. -/
theorem decode (h : p.Lifts A B) (s : p.Section) (q : Partition N) (n : ℕ)
    (x y : N) (hx : s.mark x = s.mark y)
    (hw : A.word (s.code B q) n (p.proj x) = A.word (s.code B q) n (p.proj y)) :
    B.word q n x = B.word q n y := by
  have he (m : ℕ) (hm : m < n) :
      (s.code B q).code (p.proj ((B.act 1)^[m] x)) =
      (s.code B q).code (p.proj ((B.act 1)^[m] y)) := by
    rw [h.iterate,h.iterate]
    exact congrFun hw ⟨m,hm⟩
  have hh (m : ℕ) (hm : m ≤ n) :
      s.mark ((B.act 1)^[m] x) = s.mark ((B.act 1)^[m] y) := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (s.read B q (ih (by omega)) (he m hm)).2
  funext i
  exact (s.read B q (hh i.val i.isLt.le) (he i.val i.isLt)).1

end Flows.Anosov.Double.Lifts
