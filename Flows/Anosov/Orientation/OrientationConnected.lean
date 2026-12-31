module

public import Flows.Anosov.Orientation.OrientationCover

/-! # Connectedness over a nonorientable base -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    {s : Set (Sheet M)}

/-- Orientation from a section.
Use an open subset choosing one point over each base point. -/
theorem oriented_of_section (A : Flow M) (hs : IsOpen s)
    (hu : base '' s = univ) (hv : base '' sᶜ = univ) : A.Oriented := by
  have h : ∀ x, ∃ a ∈ s, a.base = x :=
    fun x => show x ∈ base '' s by rw [hu]; trivial
  choose f hf he using h
  have hi : InjOn base s := by
    intro x hx y hy hxy
    apply ((fiber _ _).mp hxy).resolve_right
    intro h'
    have : y.base ∈ base '' sᶜ := by rw [hv]; trivial
    obtain ⟨z,hz,hzy⟩ := this
    rcases (fiber z y).mp hzy with rfl|hz'
    · exact hz hy
    exact hz ((hz'.trans h'.symm).symm ▸ hx)
  let U (x : M) := base '' ((chartAt Space (f x)).source ∩ s)
  refine ⟨U,fun x => (f x).dir,fun x => ?_,?_⟩
  · refine ⟨projection.isOpenMap _ ((chartAt Space (f x)).open_source.inter hs),
      ⟨f x,⟨mem_chart_source _ _,hf x⟩,he x⟩,?_,(f x).abs_dir⟩
    rintro _ ⟨z,⟨hz,_⟩,rfl⟩
    rw [← he x]
    exact hz.1
  intro x y z hx hy
  obtain ⟨u,⟨h₁,h₂⟩,rfl⟩ := hx
  obtain ⟨v,⟨h₃,h₄⟩,hv⟩ := hy
  obtain rfl := hi h₄ h₂ hv
  simpa only [he] using positive h₁ h₃

/-- Connectedness of the orientation cover.
A separation would supply an orientation on the base. -/
theorem connected (A : Flow M) (ha : ¬ A.Oriented) : ConnectedSpace (Sheet M) := by
  let := A.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine connectedSpace_iff_clopen.mpr ⟨⟨⟨x,1,abs_one⟩⟩,?_⟩
  intro s hs
  by_contra he
  have hu (u : Set (Sheet M)) (hc : IsClopen u) (hn : u.Nonempty) : base '' u = univ :=
    IsClopen.eq_univ ⟨proper.isClosedMap _ hc.1,projection.isOpenMap _ hc.2⟩ (hn.image _)
  exact ha (oriented_of_section A hs.isOpen
    (hu s hs (nonempty_iff_ne_empty.mpr (fun h => he (.inl h))))
    (hu _ hs.compl (ssubset_univ_iff_nonempty_compl.mp
      (ssubset_of_subset_of_ne (subset_univ _) (fun h => he (.inr h))))))

end Flows.Anosov.Orientation.Sheet
