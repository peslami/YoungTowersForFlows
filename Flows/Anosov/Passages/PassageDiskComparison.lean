module

public import Flows.Anosov.Passages.PassageDiskWidths

/-! # Uniform estimates on the initial disk -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {η α K : ℝ} {f : M → ℝ}

/-- Comparisons with a prescribed itinerary property.
Combine the scalar derivative estimates and integral comparisons on the same itinerary. -/
theorem Slice.comparison_with (h : Reference A V) (he : 0 < η) (he' : η ≤ 1)
    (s : Finset (Box A)) (hn : s.Nonempty)
    {Q : ∀ n, Itinerary A n → Prop} (hQ : Covered s Q)
    (hr : ∀ W ∈ s, ∀ p ∈ W.outerBox, ChartRegular η W.b p)
    (hf : Flows.Framework.HolderControl f α K) (ha : 0 < α) :
    ∃ r D m H l L B : ℝ, 0 < r ∧ 0 < m ∧ 0 ≤ H ∧ 0 < l ∧ 0 < L ∧
      ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ Q n S ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (disk U.b (x,y)) ∧
        U.b (disk U.b (x,y)) = ((x,y),0)) ∧
      Regular S.f R.I n m H η ∧ Regular S.g R.J n m H η ∧
      ∀ i ≤ n,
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
  obtain ⟨m,H,hm,hH,hb⟩ := constants_flight he he' s hn hr
  obtain ⟨r,C,ν,h₀,hC,hν,ht⟩ := Slice.disk_widths_with s hn hQ
  obtain ⟨l,L,hl,hL,hj⟩ := h.iterated s hn
  obtain ⟨B,hi'⟩ := Itinerary.integral A hf ha
  refine ⟨r,distortionBound m H η ν (C*r),m,H,l,L,B,h₀,hm,hH,hl,hL,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,hQ',hp,hd⟩ := ht U hu n R
  have hr' := S.steps hm hH he
    (fun i hi => hb _ (hw i hi.le) _ (hw (i+1) hi)) (I := R.I) (J := R.J)
    ⟨_,R.hx⟩ ⟨_,R.hy⟩ (fun x hx y hy => ⟨_,(hp x hx y hy).1,by rw [hs,(hp x hx y hy).2]⟩)
  refine ⟨S,hs,hw,hQ',hp,hr'.1,hr'.2,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := distortion hr'.1 hr'.2 hν (mul_nonneg hC h₀.le)
    (fun j hj => (hd j hj.le).1) (fun j hj => (hd j hj.le).2) hi
  refine ⟨h₁,h₂,?_⟩
  intro x hx y hy
  constructor
  · have hh := hj n S hw _ (hp x hx y hy).1 i hi
    rw [hs,(hp x hx y hy).2] at hh
    exact hh
  intro u hu' v hv
  apply hi' n S i hi _ _ _ (hp x hx y hy).1 (hp u hu' v hv).1 (hp x hx v hv).1
  · rw [hs,(hp _ hx _ hy).2,(hp _ hx _ hv).2]
  rw [hs,(hp _ hu' _ hv).2,(hp _ hx _ hv).2]

/-- Comparisons for all initial disk points.
Bound logarithmic distortion and compare the transverse Jacobian and the orbit integrals. -/
theorem Slice.comparison (h : Reference A V) (he : 0 < η) (he' : η ≤ 1)
    (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core)
    (hr : ∀ W ∈ s, ∀ p ∈ W.outerBox, ChartRegular η W.b p)
    (hf : Flows.Framework.HolderControl f α K) (ha : 0 < α) :
    ∃ r D m H l L B : ℝ, 0 < r ∧ 0 < m ∧ 0 ≤ H ∧ 0 < l ∧ 0 < L ∧
      ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (disk U.b (x,y))) ∧
      Regular S.f R.I n m H η ∧ Regular S.g R.J n m H η ∧
      ∀ i ≤ n,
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
  obtain ⟨r,D,m,H,l,L,B,h₀,hm,hH,hl,hL,ht⟩ :=
    Slice.comparison_with h he he' s hn (covered s hn hc) hr hf ha
  refine ⟨r,D,m,H,l,L,B,h₀,hm,hH,hl,hL,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,_,hp,hd⟩ := ht U hu n R
  exact ⟨S,hs,hw,fun x hx y hy => (hp x hx y hy).1,hd⟩

end Flows.Anosov.Passage
