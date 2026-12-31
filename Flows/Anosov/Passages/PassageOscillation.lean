module

public import Flows.Anosov.Passages.PassageWidth
public import Flows.Anosov.Passages.PassageSteps

/-! # Uniform logarithmic oscillation on a strong rectangle -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {η : ℝ}

/-- Distortion on every initial segment.
Apply the common one-step constants and the width bounds of the tracked slice. -/
theorem Slice.oscillation (he : 0 < η) (he' : η ≤ 1)
    (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core)
    (hr : ∀ W ∈ s, ∀ p ∈ W.outerBox, ChartRegular η W.b p) :
    ∃ r D m H : ℝ, 0 < r ∧ 0 < m ∧ 0 ≤ H ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y)) ∧
      Regular S.f R.I n m H η ∧ Regular S.g R.J n m H η ∧
      ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        |log |deriv (coord S.f i) x| - log (|deriv (coord S.f i) u|)| ≤ D) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        |log |deriv (coord S.g i) y| - log (|deriv (coord S.g i) v|)| ≤ D) := by
  obtain ⟨m,H,hm,hH,hb⟩ := constants_flight he he' s hn hr
  obtain ⟨r,C,ν,h₀,hC,hν,ht⟩ := Slice.track s hn hc
  refine ⟨r,distortionBound m H η ν (C*r),m,H,h₀,hm,hH,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,hp,hl⟩ := ht U hu n R
  have hf := S.steps hm hH he
    (fun i hi => hb _ (hw i hi.le) _ (hw (i+1) hi)) (I := R.I) (J := R.J)
    ⟨_,R.hx⟩ ⟨_,R.hy⟩ (fun x hx y hy => ⟨_,hp x hx y hy,by rw [hs,R.labels _ hx _ hy]⟩)
  exact ⟨S,hs,hw,hp,hf.1,hf.2,fun i hi => distortion hf.1 hf.2 hν
    (mul_nonneg hC h₀.le) (fun j hj => (hl j hj.le).1) (fun j hj => (hl j hj.le).2) hi⟩

end Flows.Anosov.Passage
