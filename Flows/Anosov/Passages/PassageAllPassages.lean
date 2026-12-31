module

public import Flows.Anosov.Passages.PassageTracked

/-! # Uniform estimates for all passages -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- For Lemma 11.6. Passage estimates.
Use the same atlas for the mixed derivatives and for the width, distortion, Jacobian and integral comparisons. -/
theorem all_passages (A : Flow M) :
    ∃ (η C ν r H : ℝ) (s : Finset (Box A)),
    0 < η ∧ η < 1 ∧ 0 ≤ C ∧ 0 < ν ∧ 0 < r ∧ 0 ≤ H ∧ s.Nonempty ∧
    (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
    (∀ U ∈ s, ∀ n (R : Slice U n r), ∃ S, R.Tracks s S) ∧
    (∀ n (S : Itinerary A n), (∀ j ≤ n, S.W j ∈ s) →
      ∀ i < n, TimeEstimate η H (S.a i) (S.realized i)) ∧
    ∀ (V : Volume M), Reference A V → ∀ (f : M → ℝ) (α K : ℝ),
      Flows.Framework.HolderControl f α K → 0 < α →
    ∃ D m h l L B : ℝ, 0 < m ∧ 0 ≤ h ∧ 0 < l ∧ 0 < L ∧
      ∀ U : Box A, ∀ n (R : Slice U n r) (S : Itinerary A n), R.Tracks s S →
      Regular S.f R.I n m h η ∧ Regular S.g R.J n m h η ∧
      ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) ∧
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        |log |deriv (coord S.f i) x| - log (|deriv (coord S.f i) u|)| ≤ D) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        |log |deriv (coord S.g i) y| - log (|deriv (coord S.g i) v|)| ≤ D) ∧
      ∀ x ∈ R.I, ∀ y ∈ R.J,
      (∃ J : ℝ, Jacobian A V i (disk U.b (x,y)) J ∧ 0 < J ∧
        |deriv (coord S.f i) x * deriv (coord S.g i) y| ∈ Icc (l*J) (L*J)) ∧
      ∀ u ∈ R.I, ∀ v ∈ R.J,
        |(∫ t in (0:ℝ)..(i:ℝ), f (A.act t (disk U.b (x,y)))) -
          (∫ t in (0:ℝ)..(i:ℝ), f (A.act t (disk U.b (u,v))))| ≤ B := by
  obtain ⟨η,he,he',hu,hs,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨H,hH,ht⟩ := all_times s hn hD hu hs he he'.le
  obtain ⟨r,h₀,hR⟩ := Slice.tracks s hn hc
  obtain ⟨C,ν,hC,hν,hd⟩ := Slice.tracked_widths s hn
  refine ⟨η,C,ν,r,H,s,he,he',hC,hν,h₀,hH,hn,hc,hR,ht,?_⟩
  intro V h f α K hf ha
  obtain ⟨m,k,hm,hk,hb⟩ := constants_flight he he'.le s hn
    (fun U hU p hp => (hD U hU p hp).regular)
  obtain ⟨l,L,hl,hL,hj⟩ := h.iterated s hn
  obtain ⟨B,hi'⟩ := Itinerary.integral A hf ha
  refine ⟨distortionBound m k η ν (C*r),m,k,l,L,B,hm,hk,hl,hL,?_⟩
  intro U n R S hS
  have hd' := hd r h₀ U n R S hS
  obtain ⟨hW,hw,_,_,hp'⟩ := hS
  have hp (x) (hx : x ∈ R.I) (y) (hy : y ∈ R.J) := (hp' x hx y hy).2.2
  have hr := S.steps hm hk he
    (fun i hi => hb _ (hw i hi.le) _ (hw (i+1) hi)) (I := R.I) (J := R.J)
    ⟨_,R.hx⟩ ⟨_,R.hy⟩ (fun x hx y hy => ⟨_,(hp x hx y hy).1,by rw [hW,(hp x hx y hy).2]⟩)
  refine ⟨hr.1,hr.2,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := distortion hr.1 hr.2 hν (mul_nonneg hC h₀.le)
    (fun j hj => (hd' j hj.le).1) (fun j hj => (hd' j hj.le).2) hi
  refine ⟨(hd' i hi).1,(hd' i hi).2,h₁,h₂,?_⟩
  intro x hx y hy
  constructor
  · have hh := hj n S hw _ (hp x hx y hy).1 i hi
    rw [hW,(hp x hx y hy).2] at hh
    exact hh
  intro u hu' v hv
  apply hi' n S i hi _ _ _ (hp x hx y hy).1 (hp u hu' v hv).1 (hp x hx v hv).1
  · rw [hW,(hp _ hx _ hy).2,(hp _ hx _ hv).2]
  rw [hW,(hp _ hu' _ hv).2,(hp _ hx _ hv).2]

end Flows.Anosov.Passage
