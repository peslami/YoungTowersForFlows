module

public import Flows.Anosov.RelativeMotion.RelativeAtlas

/-! # Two itineraries over the same labels -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {i n k : ℕ} {J : Set ℝ}
    {S : Itinerary A n} {T : Itinerary A k} {y z η ν m H K R : ℝ}

/-- Common initial points.
Follow the same points with the given initial stable labels. -/
structure Follows (U : Box A) (J : Set ℝ) (p : ℝ → M) (S : Itinerary A n) : Prop where
  first : S.W 0 = U
  follow : ∀ z ∈ J, S.follows (p z)
  label : ∀ z ∈ J, (U.b (p z)).1.2 = z

variable {p : ℝ → M}

/-- Derivative quotient.
Use the one-step stable coefficient at consecutive depths. -/
theorem quotient (hs : Follows U J p S) (ht : Follows U J p T)
    (hf : Passage.Regular S.g J n m H η) (hg : Passage.Regular T.g J k m H η)
    (hi : i ≤ n) (hj : i+1 ≤ k) (ho : OrdConnected J)
    (hc : Comparison η m K (S.W i) (T.W (i+1)))
    {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ u ∈ J, ∀ v ∈ J, dist (coord S.g i u) (coord S.g i v) ≤ d) :
    let a := fun u => deriv (coord T.g (i+1)) u / deriv (coord S.g i) u
    (∀ u ∈ J, m ≤ |a u|) ∧ ∀ u ∈ J, ∀ v ∈ J, |a u-a v| ≤ K*d^η := by
  intro a
  let Z := fun u => (S.W i).b (A.act i (p u))
  have hm : MapsTo Z J ((S.W i).overlap (T.W (i+1))) := by
    intro u hu
    refine ⟨A.act i (p u),⟨(hs.follow _ hu).1 i hi,?_⟩,rfl⟩
    rw [mem_preimage,A.add,add_comm (1:ℝ),← Nat.cast_succ]
    exact (ht.follow _ hu).1 _ hj
  have he (u) (hu : u ∈ J) : change (S.W i) (T.W (i+1)) (Z u) = a u := by
    have hh := crossing (hs.follow _ hu) (ht.follow _ hu) hs.first ht.first hi hj
    rw [hs.label _ hu] at hh
    exact ((div_eq_iff (hf.derivative hi hu).2.1).mpr hh).symm
  have ha : ContinuousOn a J := (continuous_derivative hg hj).div
    (continuous_derivative hf hi) (fun _ hu => (hf.derivative hi hu).2.1)
  have hv (u) (hu : u ∈ J) : (Z u).1.2 = coord S.g i u := by
    unfold Z
    rw [S.read (hs.follow _ hu) hi,hs.first]
    exact congrArg _ (hs.label _ hu)
  refine ⟨fun u hu => by rw [← he u hu]; exact hc.1 _ (hm hu),?_⟩
  intro u hu v hV
  rw [← he u hu,← he v hV]
  exact hc.2 J Z d hd ho hm (ha.congr (fun u hu => he u hu))
    (fun x hx y hy => by rw [hv x hx,hv y hy]; exact hw x hx y hy) u hu v hV

end Flows.Anosov.Relative
