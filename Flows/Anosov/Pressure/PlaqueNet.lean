module

public import Flows.Anosov.Pressure.PlaquePacking

/-! # Separated covers of a compact arc -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Finite bound on the size of a separated set.
Two terminal points in one open ball of half the separation cannot be distinct. -/
theorem packing_bound {Z : Set ℝ} (hZ : IsCompact Z) (hr : 0 < r) :
    ∃ N : ℕ, ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Z →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < dist x y) → F.card ≤ N := by
  classical
  obtain ⟨S,_,hS,h⟩ := hZ.finite_cover_balls (half_pos hr)
  refine ⟨hS.toFinset.card,fun F hF hf => ?_⟩
  have he (x : ℝ) (hx : x ∈ F) : ∃ z ∈ S, dist x z < r/2 :=
    by
      obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (h (hF hx))
      exact ⟨z,hz,mem_ball.mp hd⟩
  choose! f h₁ h₂ using he
  refine Finset.card_le_card_of_injOn f (fun x hx => hS.mem_toFinset.mpr (h₁ x hx)) ?_
  intro x hx y hy heq
  by_contra hne
  have hd := dist_triangle_right x y (f x)
  rw [heq] at hd
  linarith [hf x hx y hy hne,h₂ y hy,show dist x (f y) < r/2 by rw [← heq]; exact h₂ x hx]

/-- A maximal separated family covers.
The separation and the covering distance are both read at elapsed time t. -/
theorem Translated.net (hc : Translated C) (hD : D ∈ C) (hr : 0 < r)
    (p δ t : ℝ) :
    ∃ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ δ) ∧ D.SeparatedAt t r F ∧
      ∀ x ∈ closedBall p δ, ∃ y ∈ F, D.d t y x ≤ r := by
  classical
  obtain ⟨_,_,e,_,_,hd⟩ := hc.coordinates hD t
  obtain ⟨N,hN⟩ := packing_bound ((isCompact_closedBall p δ).image e.continuous) hr
  let S := {n : ℕ | ∃ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ δ) ∧ D.SeparatedAt t r F ∧ F.card = n}
  have hb : BddAbove S := by
    refine ⟨N,?_⟩
    rintro n ⟨F,hF,h,rfl⟩
    rw [← Finset.card_image_of_injective F e.injective]
    apply hN
    · rw [Finset.coe_image]
      exact image_mono (fun x hx => mem_closedBall.mpr (by rw [dist_comm]; exact hF x hx))
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    rw [← hd]
    exact h x hx y hy (fun hxy => huv (congrArg e hxy))
  have hn : S.Nonempty := ⟨0,∅,by simp,by simp [SeparatedAt],rfl⟩
  obtain ⟨F,hF,hsep,he⟩ := Nat.sSup_mem hn hb
  refine ⟨F,hF,hsep,?_⟩
  intro x hx
  by_contra! h
  have hnot : x ∉ F := fun h' => by simpa [hd,hr.not_gt] using h x h'
  have hi : D.SeparatedAt t r (insert x F) := by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl|hu₁ <;> rcases Finset.mem_insert.mp hv with rfl|hv₁
    · contradiction
    · rw [hd,dist_comm,← hd]
      exact h v hv₁
    · exact h u hu₁
    exact hsep u hu₁ v hv₁ hne
  have hm : (insert x F).card ∈ S := by
    refine ⟨_,?_,hi,rfl⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [dist_comm]; exact mem_closedBall.mp hx
    exact hF y hy
  have := le_csSup hb hm
  rw [Finset.card_insert_of_notMem hnot,he] at this
  omega

end Flows.Anosov.Flow.LeafDistance
