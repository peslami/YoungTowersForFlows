module

public import Flows.Anosov.Pressure.PlaqueBridgeSums

/-! # Pulling a separated sum through the initial passage -/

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

/-- Pullback through a fixed passage.
Pull the entire terminal interval into the prescribed initial interval.
The initial weight on every point has the same lower bound. -/
theorem pull_sum (hf : HolderControl φ α K) (hα : 0 < α)
    (hs : 0 ≤ s) (hR : exp (-a*s)*R ≤ r/16)
    {e : ℝ ≃ₜ ℝ} (he : ∀ x, E.point (e x) = A.act s (D.point x))
    (hd : ∀ t x y, E.d t (e x) (e y) = D.d (t+s) x y) (hq : dist p q < r/16)
    (hb : ∀ x ∈ F, dist (e q) x ≤ R) (hsep : E.SeparatedAt t (r/2) F) :
    ∃ G : Finset ℝ, (∀ x ∈ G, dist p x ≤ r/8) ∧ D.SeparatedAt (t+s) (r/2) G ∧
      exp (-K*s) * ∑ y ∈ F, E.weight φ 0 t y ≤ ∑ x ∈ G, D.weight φ 0 (t+s) x := by
  classical
  refine ⟨F.image e.symm,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hh := D.contract 0 s hs q (e.symm y)
    have h₁ := hd 0 q (e.symm y)
    rw [E.initial,zero_add,e.apply_symm_apply] at h₁
    rw [D.initial,sub_zero,← h₁] at hh
    have h₂ := hh.trans ((mul_le_mul_of_nonneg_left (hb y hy) (exp_pos _).le).trans hR)
    linarith only [h₂,hq,dist_triangle p q (e.symm y)]
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    rw [← hd,e.apply_symm_apply,e.apply_symm_apply]
    exact hsep u hu v hv (fun h => hxy (congrArg e.symm h))
  rw [Finset.sum_image e.symm.injective.injOn,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [weight_split (hf.continuous hα) he,add_sub_cancel_right,e.apply_symm_apply]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hh := Visits.total_bound A hf.bound s (D.point (e.symm y))
  rw [abs_of_nonneg hs] at hh
  unfold weight logCost
  rw [exp_le_exp,mul_zero,sub_zero,neg_mul]
  exact (abs_le.mp hh).1

/-- A finite sum near the supremum.
Keep half the partition sum without requiring that a maximum exist. -/
theorem half_partition (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : Continuous φ) (hr : 0 < r) (ht : 0 ≤ t) :
    ∃ D ∈ C, ∃ p : ℝ, ∃ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ r) ∧
      D.SeparatedAt t (r/2) F ∧
      partitionSum C φ r t / 2 ≤ ∑ x ∈ F, D.weight φ 0 t x := by
  have hh := half_lt_self (partition_pos hn hu ha hf hr ht)
  obtain ⟨D,hD⟩ := hn
  have hne : (sums C φ r t).Nonempty := ⟨_,single_mem hD hr 0⟩
  obtain ⟨_,⟨E,hE,p,F,hF,hs,rfl⟩,he⟩ := exists_lt_of_lt_csSup hne hh
  exact ⟨E,hE,p,F,hF,hs,he.le⟩

end Flows.Anosov.Flow.LeafDistance
