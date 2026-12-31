import Flows.Billiards3D.Chains.Patch
/-! # Patching local conull classes on a connected parameter set -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {f : E → E} {R : E → E → Prop}
  {S : Set E} {x y p : E}

def nearClass (μ : Measure E) (R : E → E → Prop) (f : E → E) (x : E) : Set E :=
  {p | ∃ U ∈ 𝓝 p, ∀ᵐ v ∂μ, v ∈ f '' U → R x v}

omit [IsFiniteMeasure μ] in
theorem near_open : IsOpen (nearClass μ R f x) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U,hU,h⟩ := hp
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  exact ⟨U,hy,h⟩

theorem near_related (sym : ∀ {a b}, R a b → R b a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (hp : ∀ U ∈ 𝓝 p, 0 < μ.real (f '' U))
    (hx : p ∈ nearClass μ R f x) (hy : p ∈ nearClass μ R f y) : R x y := by
  obtain ⟨U,hU,h⟩ := hx
  obtain ⟨V,hV,g⟩ := hy
  refine Patch.merge sym tr h g ?_
  exact (hp (U ∩ V) (inter_mem hU hV)).trans_le (measureReal_mono (image_inter_subset _ _ _))

theorem near_spread (sym : ∀ {a b}, R a b → R b a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (hc : IsConnected S) (hp : ∀ p ∈ S, ∀ U ∈ 𝓝 p, 0 < μ.real (f '' U))
    (hl : ∀ p ∈ S, ∃ U ∈ 𝓝 p, Patch.Full μ R (f '' U)) :
    ∃ x : E, S ⊆ nearClass μ R f x := by
  obtain ⟨p,hp'⟩ := hc.nonempty
  obtain ⟨U,hU,x,hx⟩ := hl _ hp'
  let A := nearClass μ R f
  let B := ⋃ y, ⋃ (_ : ¬ R x y), A y
  have ho : IsOpen B := isOpen_iUnion fun y => isOpen_iUnion fun _ => near_open
  have cover : S ⊆ A x ∪ B := by
    intro q hq
    obtain ⟨V,hV,y,hy⟩ := hl _ hq
    by_cases h : R x y
    · exact Or.inl ⟨V,hV,hy.mono fun v hv hv' => tr h (hv hv')⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨y,h,V,hV,hy⟩)
  have empty (q : E) (hq : q ∈ S) (ha : q ∈ A x) (hb : q ∈ B) : False := by
    obtain ⟨y,h,hb⟩ := mem_iUnion₂.mp hb
    exact h (near_related sym tr (hp q hq) ha hb)
  refine ⟨x,?_⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.isPreconnected (A x) B near_open ho cover
    (eq_empty_of_forall_notMem fun q h => empty q h.1 h.2.1 h.2.2) with h|h
  · exact h
  exact (empty p hp' ⟨U,hU,hx⟩ (h hp')).elim

omit [IsFiniteMeasure μ] in
theorem near_countable [SecondCountableTopology E] (h : S ⊆ nearClass μ R f x) :
    ∀ᵐ v ∂μ, v ∈ f '' S → R x v := by
  have hh : ∀ p : S, ∃ U : Set E, IsOpen U ∧ (p:E) ∈ U ∧
      ∀ᵐ v ∂μ, v ∈ f '' U → R x v := by
    intro p
    obtain ⟨V,hV,hv⟩ := h p.property
    obtain ⟨U,hs,ho,hp⟩ := mem_nhds_iff.mp hV
    exact ⟨U,ho,hp,hv.mono fun _ hv' hmem => hv' (image_mono hs hmem)⟩
  choose U ho hu ha using hh
  obtain ⟨r,hr,hc⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U ho
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hu _⟩)
  let := hr.to_subtype
  filter_upwards [ae_all_iff.mpr (fun p : r => ha p)] with v hv
  rintro ⟨y,hy,rfl⟩
  obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp (hc hy)
  exact hv ⟨p,hp⟩ ⟨y,hyp,rfl⟩
end Flows.Billiards3D.Section.Polygon.Passage
end
