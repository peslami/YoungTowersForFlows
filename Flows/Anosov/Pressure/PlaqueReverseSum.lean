module

public import Flows.Anosov.Pressure.PlaqueReverseSeparated

/-! # Comparison of reversed sums with forward sums -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Visits
variable {Q b u n : ℝ} {G : LeafDistance A.backward ℝ a}

/-- Uniform comparison for a reversed finite set.
Reverse each orbit segment and track it from the same prescribed arc.
Group the projections by their passage times. The earlier crossing in reversed time distinguishes all the projections. -/
theorem reverse_sum (ht : A.Transitive) (hu : ∀ D ∈ C, D.UnitLine)
    (hc : Translated C) (hn : C.Nonempty) (ha : 0 < a)
    (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hcross : ∀ x y, dist x y ≤ 2*r → ∀ j : ℕ, r/2 < G.d j x y →
      ∃ k : ℕ, k ≤ j ∧ r/3 < dist (A.backward.act k (G.point x)) (A.backward.act k (G.point y)))
    (hb : PackingUpper C φ P r (r/2) B) (hB : 0 < B) (Q : ℝ) :
    ∃ J B' : ℝ, 0 < B' ∧ ∀ t ≥ 0, ∀ p : ℝ, ∀ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ r/8) →
      G.SeparatedAt t (r/2) F →
      exp (t*(Q-P)-J) * ∑ x ∈ F, G.weight φ Q t x ≤ B' := by
  classical
  obtain ⟨D,hD⟩ := hn
  obtain ⟨S,L,hS,h⟩ := track_finite ht hu hc ha hf hα hr (show 0 < r/24 by positivity)
  obtain ⟨u,hu',he⟩ := contraction_time ha 1 (show (0:ℝ) < 1/2 by norm_num)
  rw [mul_one] at he
  obtain ⟨J,hJ⟩ := (S.finite_toSet.image (fun s => (K+|P|)*(1+s+u)+L)).bddAbove
  refine ⟨J,(S.card+1:ℝ)*B,by positivity,?_⟩
  intro t ht' p F hF hsep
  let j := ⌈t⌉₊
  have hj : t ≤ j := Nat.le_ceil t
  have hj' : (j:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht').le
  choose τ hτ f hd hw using fun x => h D hD 0 (A.act (-j) (G.point x))
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (fun x _ => hτ x),Finset.mul_sum]
  refine le_trans (b := ∑ _i ∈ S, B) (Finset.sum_le_sum ?_) ?_
  · intro s hs'
    have hs := hS s hs'
    have hl : (K+|P|)*(1+s+u)+L ≤ J := hJ (mem_image_of_mem _ hs')
    let I := F.filter (fun x => τ x = s)
    have hv (x : ℝ) (hx : x ∈ I) := (Finset.mem_filter.mp hx).1
    have hpair (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) (hxy : x ≠ y) :
        r/2 < D.d (s+j+u) (f x) (f y) := by
      have hl : dist x y ≤ 2*r := by
        linarith only [dist_triangle_left x y p,hF x (hv x hx),hF y (hv y hy),hr]
      obtain ⟨k,hk,hh⟩ := hcross x y hl j (hsep.later ha hj x (hv x hx) y (hv y hy) hxy)
      have h₁ := hw x
      have h₂ := hw y
      rw [(Finset.mem_filter.mp hx).2] at h₁
      rw [(Finset.mem_filter.mp hy).2] at h₂
      exact reverse_separated ha hu' he.le ⟨k,by exact_mod_cast hk,hh⟩
        (fun v hv => (h₁ v hv).1) (fun v hv => (h₂ v hv).1)
    have hi : InjOn f ↑I := by
      intro x hx y hy hxy
      by_contra hne
      have hl := hpair x hx y hy hne
      obtain ⟨_,_,_,_,_,h₀⟩ := hc.coordinates hD (s+j+u)
      rw [hxy,h₀,dist_self] at hl
      exact (half_pos hr).not_ge hl.le
    rw [Finset.mul_sum]
    refine le_trans ?_ (hb D hD 0 (s+j+u) (by positivity) (I.image f) ?_ ?_)
    · rw [Finset.sum_image hi]
      apply Finset.sum_le_sum
      intro x hx
      have ht₁ := (hw x j (ht'.trans hj)).2
      rw [(Finset.mem_filter.mp hx).2] at ht₁
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_sub_left hl _))
        (exp_pos _).le).trans (reverse_weight hf hα hs hu' hj hj' _ _ ht₁)
    · intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact hd x
    intro v hv w hw' hvw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw'
    exact hpair x hx y hy (fun he => hvw (congrArg f he))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB.le

end Flows.Anosov.Flow.LeafDistance
