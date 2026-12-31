module

public import Flows.Anosov.Pressure.PlaqueMasses
public import Flows.Anosov.Equilibrium.AppendixCenterLines

/-! # The conformal family at the growth rate -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Equilibrium

/-- Existence of complete unit lines.
Use the horizontal center of any box in the finite atlas. -/
theorem lines_nonempty (A : Flow M)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) :
    {D : LeafDistance A ℝ a | D.UnitLine}.Nonempty := by
  obtain ⟨_,_,_,_,_,_,⟨U,_⟩,_⟩ := Passage.disk_atlas A
  obtain ⟨γ,_,hg,hs,_⟩ := center_line U
  exact ⟨hg.intrinsic hs he,hg,hs,fun _ _ _ => rfl⟩

/-- Conformal family at the partition growth rate.
The covering radius is retained and the family contains all complete
unit parametrizations. -/
theorem family_of_local (ha : 0 < a)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (ht : 0 ≤ t) (he' : exp (-a*t) ≤ 1/2) (hc : 0 < c)
    (h : LocalSums {D : LeafDistance A ℝ a | D.UnitLine} φ r t c) :
    ∃ P : ℝ, Normalized {D : LeafDistance A ℝ a | D.UnitLine} φ P r ∧
      ∃ F : PlaqueFamily A φ P, F.a = a ∧ F.r = r ∧
      F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} := by
  obtain ⟨P,_,hb,l,L,hm⟩ := h.masses (translated_lines he) (lines_nonempty A he)
    (fun _ hD => hD) ha hf hα hr ht he' hc
  exact ⟨P,hb,⟨a,ha,_,r,r/4,r,l,L,hr,hr,translated_lines he,
    fun _ hD => UnitLine.arc hD ha,hm⟩,rfl,rfl,rfl⟩


end Flows.Anosov.Flow.LeafDistance
