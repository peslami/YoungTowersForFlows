module

public import Flows.Anosov.Passages.PassageTravelSum
public import Flows.Anosov.Passages.PassageDiskComparison

/-! # Passages with control on the full step balls -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Mixed derivatives at realized coordinates.
Evaluate the bounds on the step ball along the itinerary. -/
theorem Itinerary.at_labels {s : Box A} {n i : ℕ} {η C r : ℝ}
    {S : Itinerary A n} {R : Slice s n r} (hs : S.W 0 = s)
    (ht : S.timeBound η C)
    (hp : ∀ x ∈ R.I, ∀ y ∈ R.J,
      S.follows (disk s.b (x,y)) ∧ s.b (disk s.b (x,y)) = ((x,y),0))
    (hi : i < n) :
    ∃ k : ℝ × ℝ → ℝ, ∀ x ∈ R.I, ∀ y ∈ R.J,
      let w := (coord S.f i x,coord S.g i y)
      HasDerivAt (fun t => Mixed.dy (S.a i) (t,w.2)) (k w) w.1 ∧
      HasDerivAt (fun t => Mixed.dx (S.a i) (w.1,t)) (k w) w.2 ∧
      |k w| ≤ C ∧ ∀ u ∈ R.I, ∀ v ∈ R.J,
        let z := (coord S.f i u,coord S.g i v)
        |k w-k z| ≤ C * ‖w-z‖^η := by
  obtain ⟨k,hk⟩ := ht i hi
  have hb (x) (hx : x ∈ R.I) (y) (hy : y ∈ R.J) :
      (coord S.f i x,coord S.g i y) ∈ ball (S.center i).1 (S.radius i) :=
    S.in_ball (u := (x,y)) (hp x hx y hy).1 (by rw [hs,(hp x hx y hy).2]) hi
  refine ⟨k,?_⟩
  intro x hx y hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hk _ (hb x hx y hy)
  exact ⟨h₁,h₂,h₃,fun u hu v hv => h₄ _ (hb u hu v hv)⟩

/-- Combined estimates for a selected itinerary.
Choose the itinerary satisfying the time bounds and apply the disk comparisons. -/
theorem passages (A : Flow M) :
    ∃ (η C : ℝ) (s : Finset (Box A)), 0 < η ∧ η < 1 ∧ 0 ≤ C ∧ s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      ∀ (V : Volume M), Reference A V → ∀ (f : M → ℝ) (α K : ℝ),
      Flows.Framework.HolderControl f α K → 0 < α →
    ∃ r D m H l L B : ℝ, 0 < r ∧ 0 < m ∧ 0 ≤ H ∧ 0 < l ∧ 0 < L ∧
      ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ S.timeBound η C ∧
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
  obtain ⟨η,he,he',hu,hs,s,hn,hc,hD⟩ := disk_atlas A
  obtain ⟨C,hC,ht⟩ := common_time s hn hc hD hu hs he he'.le
  refine ⟨η,C,s,he,he',hC,hn,hc,?_⟩
  intro V h f α K hf ha
  exact Slice.comparison_with h he he'.le s hn (Q := fun _ S => S.timeBound η C)
    ht (fun U hU p hp => (hD U hU p hp).regular) hf ha

end Flows.Anosov.Passage
