module

public import Flows.Anosov.Arcs.ArcBox

/-! # Uniform separation inside a strong box -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

/-- Inner parameter set.
The stable support is fixed across the entire family of past labels. -/
def inner (b : Box P) (S : Set ℝ) : Set Coordinates :=
  (b.inner ×ˢ S) ×ˢ Icc (-(b.h/2)) (b.h/2)

theorem inner_subset (b : Box P) {S : Set ℝ} (hS : S ⊆ interior b.J) :
    inner b S ⊆ parameters b := by
  intro p hp
  have h := half_lt_self b.height
  exact ⟨⟨interior_subset (b.inside hp.1.1),interior_subset (hS hp.1.2)⟩,
    (neg_lt_neg h).trans_le hp.2.1,hp.2.2.trans_lt h⟩

/-- Interior of the physical box. -/
def OpenBox (b : Box P) : Prop :=
  ∀ x ∈ interior b.I, ∀ y ∈ interior b.J, ∀ s ∈ Ioo (-b.h) b.h,
    place b ((x,y),s) ∈ interior (place b '' parameters b)

/-- Uniform separation.
The interior of the physical box contains a fixed neighborhood of
the compact image of the inner parameter set. -/
theorem separated (b : Box P) (hp : ContinuousOn (place b) (parameters b)) (ho : OpenBox b) {S : Set ℝ}
    (hs : IsCompact S) (hi : S ⊆ interior b.J) :
    ∃ r > 0, ∀ z ∈ inner b S, ∀ p, p ∉ place b '' parameters b → r ≤ dist (place b z) p := by
  have hk : IsCompact (inner b S) := (b.innerCompact.prod hs).prod isCompact_Icc
  have hc := hk.image_of_continuousOn (hp.mono (inner_subset b hi))
  have hm : place b '' inner b S ⊆ interior (place b '' parameters b) := by
    rintro _ ⟨⟨⟨x,y⟩,s⟩,hz,rfl⟩
    have hx := b.inside hz.1.1
    have hy := hi hz.1.2
    have ht := (inner_subset b hi hz).2
    exact ho x hx y hy s ht
  obtain ⟨r,hr,h⟩ := hc.exists_thickening_subset_open isOpen_interior hm
  refine ⟨r,hr,?_⟩
  intro z hz p hp'
  exact le_of_not_gt (fun he => hp' (interior_subset (h
    (mem_thickening_iff.mpr ⟨place b z,mem_image_of_mem _ hz,by rwa [dist_comm]⟩))))

end Flows.Anosov.Arcs
