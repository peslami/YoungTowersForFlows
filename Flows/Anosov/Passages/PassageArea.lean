module

public import Flows.Anosov.Passages.PassageFrame

/-! # Change of transverse area -/

@[expose] public section
open Manifold Set
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {p : M} {V : Volume M} {T J a d : ℝ}

/-- Transport of a transverse pair.
Use invariance of the flow generator. -/
theorem Jacobian.transport (h : Jacobian A V T p J) (x y : TangentSpace I₃ p) :
    area (V (A.act T p)) (A.X (A.act T p))
      (mfderiv I₃ I₃ (A.act T) p x) (mfderiv I₃ I₃ (A.act T) p y) =
      J * area (V p) (A.X p) x y := by
  let L := mfderiv I₃ I₃ (A.act T) p
  have he : (fun i => L (![A.X p,x,y] i)) = ![A.X (A.act T p),L x,L y] := by
    funext i
    fin_cases i
    · exact A.generator_invariant T p
    · rfl
    · rfl
  have hi := h ![A.X p,x,y]
  rw [he] at hi
  exact hi

/-- Exact area formula.
Evaluate the transformed triple by removing both vertical components. -/
theorem Jacobian.eq (h : Jacobian A V T p J)
    (hb : A.Adapted b) (hp : p ∈ b.source) (hc : A.Adapted c) (hq : A.act T p ∈ c.source)
    (hx : (chartVector c (A.act T p) (mfderiv I₃ I₃ (A.act T) p (axis hb hp (1,0)))).1 = (a,0))
    (hy : (chartVector c (A.act T p) (mfderiv I₃ I₃ (A.act T) p (axis hb hp (0,1)))).1 = (0,d)) :
    |a*d| * density V hc hq = J * density V hb hp := by
  obtain ⟨s,hs⟩ := decompose hc hq _ (1,0) a (hx.trans (by simp))
  obtain ⟨t,ht⟩ := decompose hc hq _ (0,1) d (hy.trans (by simp))
  have he := h.transport (axis hb hp (1,0)) (axis hb hp (0,1))
  rw [hs,ht,area_scale] at he
  exact he

/-- Comparison by density bounds.
Use positive lower and upper bounds at both endpoints. -/
theorem comparable {m K u v : ℝ} (hm : 0 < m) (hu : u ∈ Icc m K) (hv : v ∈ Icc m K)
    (he : |a*d| * v = J * u) :
    |a*d| ∈ Icc (m/K * J) (K/m * J) := by
  have hK := hm.trans_le (hu.1.trans hu.2)
  have hJ : 0 ≤ J := nonneg_of_mul_nonneg_left
    ((mul_nonneg (abs_nonneg _) (hm.le.trans hv.1)).trans he.le) (hm.trans_le hu.1)
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    linarith only [he,mul_le_mul_of_nonneg_left hu.1 hJ,mul_le_mul_of_nonneg_left hv.2 (abs_nonneg (a*d))]
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [he,mul_le_mul_of_nonneg_left hu.2 hJ,mul_le_mul_of_nonneg_left hv.1 (abs_nonneg (a*d))]

end Flows.Anosov.Passage
