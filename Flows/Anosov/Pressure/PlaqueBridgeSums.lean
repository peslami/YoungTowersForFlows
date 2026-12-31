module

public import Flows.Anosov.Pressure.PlaqueBridgeSeparation

/-! # Transferring finite separated sums between nearby centers -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}
variable {B R : ℝ} {p q : ℝ} {n : ℕ} {F : Finset ℝ}

/-- Weight after extending a tracked orbit.
The loss in the extra interval uses only the uniform bound on the potential. -/
theorem extended_weight (hf : HolderControl φ α K) (hα : 0 < α)
    {x y : ℝ} (hs : 0 ≤ s)
    (h : |total A φ t (D.point x) - total A φ t (E.point y)| ≤ B) :
    exp (-B-K*s) * D.weight φ 0 t x ≤ E.weight φ 0 (t+s) y := by
  unfold weight logCost
  rw [Visits.total_add A (hf.continuous hα),← exp_add,exp_le_exp]
  have hb := Visits.total_bound A hf.bound s (A.act t (E.point y))
  rw [abs_of_nonneg hs] at hb
  linarith only [(abs_le.mp hb).1,(abs_le.mp h).2]

/-- Transfer of finite sums.
For every sufficiently small radius the same constants apply to all
nearby centers. Take any further time with expansion at least two. -/
theorem transfer_sums (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∃ η R B : ℝ, 0 < η ∧ 0 < R ∧
      ∀ s ≥ 0, exp (-a*s) ≤ 1/2 → ∀ D ∈ C, ∀ E ∈ C, ∀ p q,
        dist (D.point p) (E.point q) < η → ∀ n : ℕ, ∀ F : Finset ℝ,
          (∀ x ∈ F, dist p x ≤ r) → D.SeparatedAt n (r/2) F →
          ∃ G : Finset ℝ, (∀ y ∈ G, dist q y ≤ R) ∧ E.SeparatedAt (n+s) (r/2) G ∧
            exp (-B-K*s) * ∑ x ∈ F, D.weight φ 0 n x ≤ ∑ y ∈ G, E.weight φ 0 (n+s) y := by
  classical
  obtain ⟨δ,hd,hk⟩ := crossing_scale A a
  refine ⟨δ,hd,?_⟩
  intro r hr
  have hp := hr.1
  obtain ⟨η,R,B,hη,hR,h⟩ := weighted_transfer hu hc ha hf hα r (show 0 < r/24 by positivity)
  refine ⟨η,R,B,hη,hR,?_⟩
  intro s hs he D hD E hE p q hq n F hF hsep
  choose! f hb hw using fun x (hx : x ∈ F) => h D hD E hE p q hq x (hF x hx)
  have hh (x : ℝ) (hx : x ∈ F) (y : ℝ) (hy : y ∈ F) (hxy : x ≠ y) :
      r/2 < E.d (n+s) (f x) (f y) := by
    have hle : dist x y ≤ 2*r := by
      linarith only [dist_triangle_left x y p,hF x hx,hF y hy]
    have hc' := hk r hr D (hu D hD) x y hle n (hsep x hx y hy hxy)
    exact restore_separation hs he (separation_transfer ha hc'
      (fun t ht => (hw x hx t ht).1) (fun t ht => (hw y hy t ht).1))
  have hi : InjOn f (↑F : Set ℝ) := by
    intro x hx y hy heq
    by_contra hn
    have hl := hh x hx y hy hn
    rw [(hu E hE).length,heq,dist_self] at hl
    exact (half_pos hp).not_ge hl.le
  refine ⟨F.image f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hb x hx
  · intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact hh x hx y hy (fun h' => huv (congrArg f h'))
  rw [Finset.sum_image hi,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => extended_weight hf hα hs (hw x hx n (by positivity)).2

end Flows.Anosov.Flow.LeafDistance
