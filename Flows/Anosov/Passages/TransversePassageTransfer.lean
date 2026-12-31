module

public import Flows.Anosov.Passages.TransverseDiskTransfer
public import Flows.Anosov.Passages.PassageAllPassages
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Transport throughout a tracked passage -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {n i : ℕ} {K H η r : ℝ} {I D R : Set ℝ}

/-- Injectivity on a coordinate interval.
Use nonvanishing of the derivative and Rolle’s theorem. -/
theorem one_to_one {f : ℕ → ℝ → ℝ} (h : Passage.Regular f I n K H η)
    (ho : OrdConnected I) (hi : i ≤ n) :
    ContinuousOn (Passage.coord f i) I ∧ InjOn (Passage.coord f i) I := by
  have hc : ContinuousOn (Passage.coord f i) I :=
    fun _ hx => (h.derivative hi hx).1.continuousAt.continuousWithinAt
  have hn {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hlt : x < y)
      (he : Passage.coord f i x = Passage.coord f i y) : False := by
    have hs := ho.out hx hy
    obtain ⟨u,hu,he'⟩ := exists_deriv_eq_zero hlt (hc.mono hs) he
    exact (h.derivative hi (hs (Ioo_subset_Icc_self hu))).2.1 he'
  refine ⟨hc,?_⟩
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => hn hy hx h he.symm)
    (le_of_not_gt fun h => hn hx hy h he)

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {s : Finset (Passage.Box A)}
    {U : Passage.Box A} {S : Passage.Itinerary A n} {B : Passage.Slice U n r}
    {μ : Measure M} {m m' : Measure (ℝ × ℝ)}

/-- Transport of Borel rectangles.
Use injectivity on both label intervals and the two disk projection formulas. -/
theorem passage_transfer (hs : B.Tracks s S) (ho : OrdConnected B.I) (ho' : OrdConnected B.J)
    (hu : Passage.Regular S.f B.I n K H η) (hv : Passage.Regular S.g B.J n K H η)
    (hi : i ≤ n) (hb : InBox μ U.b m) (he : InBox μ (S.W i).b m')
    (ht : MeasurePreserving (A.act i) μ μ)
    (hd : D ⊆ B.I) (hr : R ⊆ B.J) (hD : MeasurableSet D) (hR : MeasurableSet R) :
    let X := Passage.coord S.f i
    let G := Passage.coord S.g i
    MeasurableSet (X '' D) ∧ MeasurableSet (G '' R) ∧
      m (D ×ˢ R) = m' ((X '' D) ×ˢ (G '' R)) := by
  intro X G
  obtain ⟨hc,hx⟩ := one_to_one hu ho hi
  obtain ⟨hc',hy⟩ := one_to_one hv ho' hi
  have ha := hD.image_of_continuousOn_injOn (hc.mono hd) (hx.mono hd)
  have ha' := hR.image_of_continuousOn_injOn (hc'.mono hr) (hy.mono hr)
  refine ⟨ha,ha',?_⟩
  rw [← prodMap_image_prod]
  apply disk_transfer U (S.W i) hb he ht (hD.prod hR)
  · rw [prodMap_image_prod]
    exact ha.prod ha'
  · intro x h₁ y h₂ hxy
    exact Prod.ext (hx (hd h₁.1) (hd h₂.1) (congrArg Prod.fst hxy))
      (hy (hr h₁.2) (hr h₂.2) (congrArg Prod.snd hxy))
  rintro ⟨x,y⟩ ⟨h₁,h₂⟩
  obtain ⟨h₀,_,_,_,h⟩ := hs
  obtain ⟨_,_,hp,hq⟩ := h x (hd h₁) y (hr h₂)
  have hm := S.start hp
  rw [h₀] at hm
  exact ⟨hm,hq,hp.1 i hi,by rw [S.read hp hi,h₀,hq]; rfl⟩

end Flows.Anosov.Transverse
