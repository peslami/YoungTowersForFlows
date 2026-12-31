module

public import Flows.Anosov.Sections.SectionExcision

/-! # Selection of a surviving unstable arc -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {T : ℝ} {B S : Set M}

/-- Selecting a new arc from the expanded arc.
For each time window only the diameter of the set of parameters
that give a visit matters. The removed sets need not be intervals. -/
theorem select_arc (P : Set M → Prop) (n : ℕ) (window : Fin n → Set ℝ)
    (ht : ∀ t ∈ Icc 0 T, ∃ j, t ∈ window j)
    (γ : ℝ → M) {a b L : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : (n:ℝ)*(2*a+b)+a ≤ L)
    (hs : MapsTo γ (Icc 0 L) (A.act T '' S))
    (hp : ∀ z : ℝ, 0 ≤ z → z+a ≤ L → P (γ '' Icc z (z+a)))
    (hd : ∀ j, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, ∀ t ∈ window j, ∀ u ∈ window j,
      A.act t (γ x) ∈ B → A.act u (γ y) ∈ B → y-x ≤ b) :
    ∃ V, P V ∧ V ⊆ A.act T '' S ∧ ∀ x ∈ V, ∀ t ∈ Icc 0 T, A.act t x ∉ B := by
  let bad (j) := {x ∈ Icc 0 L | ∃ t ∈ window j, A.act t (γ x) ∈ B}
  have small (j) : ∀ x ∈ bad j, ∀ y ∈ bad j, y-x ≤ b := by
    rintro x ⟨hx,t,ht',htx⟩ y ⟨hy,u,hu,huy⟩
    exact hd j x hx y hy t ht' u hu htx huy
  obtain ⟨z,hz,he,hdis⟩ := free_interval n bad ha hb hl small
  have sub : Icc z (z+a) ⊆ Icc 0 L := Icc_subset_Icc hz he
  refine ⟨_,hp z hz he,(hs.mono_left sub).image_subset,?_⟩
  rintro _ ⟨x,hx,rfl⟩ t htime hit
  obtain ⟨j,hj⟩ := ht t htime
  exact Set.disjoint_left.mp (hdis j) hx ⟨sub hx,t,hj,hit⟩

end Flows.Anosov.Flow
