module

public import Flows.Anosov.RelativeMotion.RelativeClose

/-! # A common itinerary for nearby points -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {m H η : ℝ}

/-- Local choice of boxes.
Use the same itinerary in a neighborhood at fixed depth. -/
theorem nearby (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∀ n : ℕ,
      ∃ S : Itinerary A n, ∀ᶠ q in 𝓝 p, ∀ R : Slice U n r,
        R.point R.x₀ R.y₀ = q → (U.b q).2 = 0 → R.Tracks s S := by
  obtain ⟨δ,hδ,h⟩ := common s hn hc
  obtain ⟨r,hr,hc⟩ := close_slices s hn hc (half_pos hδ)
  refine ⟨r,hr,?_⟩
  intro U hu p hp n
  obtain ⟨S,hs,hw,hf⟩ := h U hu p hp n
  have he : ∀ᶠ q in 𝓝 p, ∀ i ∈ Iic n, dist (A.act i q) (A.act i p) < δ/2 :=
    (eventually_all_finite (finite_Iic n)).2 (fun i _ =>
      (A.spatial i).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hδ)))
  refine ⟨S,?_⟩
  filter_upwards [he] with q hq
  intro R hR hz
  subst q
  have ht := hc U hu n R hz
  have hh (z : M) (hh : ∀ i ≤ n, dist (A.act i z) (A.act i (R.point R.x₀ R.y₀)) < δ/2) :
      S.follows z := hf z fun i hi =>
    (dist_triangle _ _ _).trans_lt ((add_lt_add (hh i hi) (hq i hi)).trans_eq (add_halves δ))
  refine ⟨hs,hw,0,by simp,?_⟩
  intro x hx y hy
  rw [A.zero]
  exact ⟨hh _ (fun i hi => (ht x hx y hy i hi).1),R.labels x hx y hy,
    hh _ (fun i hi => (ht x hx y hy i hi).2.1),(ht x hx y hy 0 (Nat.zero_le _)).2.2⟩

/-- Admissibility of a tracked passage.
Verify the comparison hypotheses on the initial interval. -/
theorem tracked (s : Finset (Box A)) (hn : s.Nonempty)
    (hm : 0 < m) (hH : 0 ≤ H) (he : 0 < η)
    (h : ∀ U ∈ s, ∀ V ∈ s, ∀ a, Estimate η m H U V a) :
    ∃ C ν : ℝ, 0 ≤ C ∧ 0 < ν ∧ ∀ r : ℝ, 0 < r →
      ∀ U : Box A, ∀ n (R : Slice U n r) (S : Itinerary A n),
      R.Tracks s S → ∀ x ∈ R.I, ∀ J ⊆ R.J, J.Nonempty →
      Eligible s U J (fun y => disk U.b (x,y)) m H η ν (C*r) S := by
  obtain ⟨C,ν,hC,hν,hd⟩ := Slice.tracked_widths s hn
  refine ⟨C,ν,hC,hν,?_⟩
  intro r hr U n R S hS x hx J hJ hn
  have hd' := hd r hr U n R S hS
  obtain ⟨hW,hw,_,_,hp'⟩ := hS
  have hp (u) (hu : u ∈ R.I) (y) (hy : y ∈ J) := (hp' u hu y (hJ hy)).2.2
  have ht := S.steps hm hH he
    (fun i hi => h _ (hw i hi.le) _ (hw (i+1) hi)) (I := R.I) (J := J)
    ⟨x,hx⟩ hn (fun u hu y hy => ⟨_,(hp u hu y hy).1,by rw [hW,(hp u hu y hy).2]⟩)
  exact ⟨⟨hW,fun y hy => (hp x hx y hy).1,fun y hy => by rw [(hp x hx y hy).2]⟩,
    hw,ht.2,fun i hi u hu v hv => (hd' i hi).2 u (hJ hu) v (hJ hv)⟩

end Flows.Anosov.Relative
