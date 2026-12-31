import Flows.Billiards3D.ExceptionalVolume.ExceptionalVolume
/-! # Joining conull pieces without measurable classes -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : X → X → Prop} {A B S : Set X} {a b : X}

def Full (μ : Measure X) (R : X → X → Prop) (S : Set X) :=
  ∃ a, ∀ᵐ x ∂μ, x ∈ S → R a x

theorem select (hp : 0 < μ.real S) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ x ∈ S, p x := by
  by_contra! hn
  have hz := measure_mono_null (show S ⊆ {x | ¬p x} from fun x hx => hn x hx) (ae_iff.mp h)
  exact hp.ne' ((measureReal_eq_zero_iff).mpr hz)

theorem merge (sym : ∀ {x y}, R x y → R y x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (ha : ∀ᵐ x ∂μ, x ∈ A → R a x) (hb : ∀ᵐ x ∂μ, x ∈ B → R b x)
    (hp : 0 < μ.real (A ∩ B)) : R a b := by
  obtain ⟨x,⟨h₁,h₂⟩,h,g⟩ := select hp (ha.and hb)
  exact tr (h h₁) (sym (g h₂))

theorem limit_full (sym : ∀ {x y}, R x y → R y x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (hp : 0 < μ.real S)
    (h : ∀ δ : ℝ, 0 < δ → ∃ a, μ.real (S \ {x | R a x}) ≤ δ) :
    Full μ R S := by
  obtain ⟨a,ha⟩ := h _ (half_pos hp)
  refine ⟨a,ae_iff.mpr ?_⟩
  apply measure_mono_null (show {x | ¬(x ∈ S → R a x)} ⊆ S \ {x | R a x} by
    intro x hx; simp at hx;exact hx)
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! hpos
  obtain ⟨b,hb⟩ := h _ (half_pos hpos)
  have hab : R a b := by
    by_contra hn
    have hs : S ⊆ (S \ {x | R a x}) ∪ (S \ {x | R b x}) := by
      intro x hx
      by_cases e : R a x
      · exact Or.inr ⟨hx,fun g => hn (tr e (sym g))⟩
      exact Or.inl ⟨hx,e⟩
    linarith [(measureReal_mono (μ:=μ) hs).trans (measureReal_union_le _ _)]
  have hs : S \ {x | R a x} ⊆ S \ {x | R b x} :=
    fun _ hx => ⟨hx.1,fun g => hx.2 (tr hab g)⟩
  linarith [measureReal_mono (μ:=μ) hs]

theorem remove (h : μ.real B < μ.real A) : 0 < μ.real (A \ B) := by
  have hs : A ⊆ (A \ B) ∪ B := by grind
  linarith [(measureReal_mono (μ:=μ) hs).trans (measureReal_union_le _ _)]

theorem miss (h : ∀ᵐ x ∂μ, x ∈ A → R a x) : μ.real (A \ {x | R a x}) = 0 :=
  (measureReal_eq_zero_iff).mpr (measure_mono_null
    (show A \ {x | R a x} ⊆ {x | ¬(x ∈ A → R a x)} from fun _ hx g => hx.2 (g hx.1)) (ae_iff.mp h))

end Patch
end Flows.Billiards3D.Section.Polygon
end
