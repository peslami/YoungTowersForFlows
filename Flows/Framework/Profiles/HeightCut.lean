module

public import Flows.Framework.Profiles.SignedReferenceSteps

/-! # Cutting and translating amplitudes -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

/-- Restriction in height. The integral of the square
can only decrease when a measurable set of heights is retained. -/
theorem HeightBound.cut {f : ℝ → ℝ} (h : HeightBound f K) {S : Set ℝ}
    (hs : MeasurableSet S) : HeightBound (S.indicator f) K := by
  have e : (fun s => S.indicator f s ^ 2) = S.indicator (fun s => f s ^ 2) := by
    ext s
    by_cases he : s ∈ S <;> simp [he]
  refine ⟨h.1,?_,?_⟩
  · rw [e]
    exact h.2.1.indicator hs
  rw [e]
  refine (integral_mono (h.2.1.indicator hs) h.2.1 ?_).trans h.2.2
  intro s
  by_cases he : s ∈ S <;> simp [he,sq_nonneg]

namespace Profile

/-- Height cut. Keep the past fixed and use
one half-open interval for all futures. -/
def cut (u : Profile X Y) (a b : ℝ) : Profile X Y where
  past := u.past
  value x := (Ico a b).indicator (u.value x)
  measurable := by
    convert u.measurable.indicator (measurable_snd (measurableSet_Ico (a := a) (b := b))) using 1
    ext p
    simp [uncurry,indicator]
  bounded := by
    obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
    refine ⟨R,K,hr,hk,fun x s he => ?_,fun x => (hu x).cut measurableSet_Ico⟩
    simp [indicator,hs x s he]

/-- Unit piece. Translate the midpoint to zero.
The same two constants control the piece and its future differences. -/
theorem Amplitude.piece [MetricSpace X] (h : u.Amplitude γ R)
    {a b : ℝ} (hl : b-a ≤ 1) :
    ((u.cut a b).shift (-((a+b)/2))).Amplitude γ 1 := by
  obtain ⟨_,A,B,ha,hb,he,hu,hd⟩ := h
  refine ⟨?_,A,B,ha,hb,he,?_,?_⟩
  · intro x s hs
    apply indicator_of_notMem
    intro hm
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
    exact hs.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · intro x
    exact ((hu x).cut measurableSet_Ico).translated (a := -((a+b)/2))
      (Eventually.of_forall fun _ => rfl)
  · intro x z
    apply ((hd x z).cut (measurableSet_Ico (a := a) (b := b))).translated (a := -((a+b)/2))
    refine Eventually.of_forall fun s => ?_
    let t := s - -((a+b)/2)
    change (Ico a b).indicator (u.value x) t - (Ico a b).indicator (u.value z) t =
      (Ico a b).indicator (fun r => u.value x r - u.value z r) t
    by_cases ht : t ∈ Ico a b <;> simp [ht]

end Profile
end
end Flows.Framework
