module

public import Flows.Anosov.Plante.PlanteLocalMass

/-! # Small mass of sufficiently small neighborhoods -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0} {δ : ℝ}
section
open Cover
variable {B : G.Cover} {Q : G.Square}

/-- Approximation of the infimum.
Choose a neighborhood within the prescribed tolerance of the infimum. -/
theorem Cover.almost_min (B : G.Cover) (Q : G.Square) (a : Axis)
    (x : G.level 0) (hd : 0 < δ) :
    ∃ U ∈ 𝓝 x, ∀ V ∈ 𝓝 x, B.mass Q a U < B.mass Q a V + δ := by
  let m := B.mass Q a
  let s := m '' (𝓝 x).sets
  have hn : s.Nonempty := ⟨_,univ,univ_mem,rfl⟩
  have hb : BddBelow s := ⟨0,by rintro _ ⟨U,_,rfl⟩; exact B.nonneg Q a U⟩
  obtain ⟨_,⟨U,hU,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf s) hd)
  refine ⟨U,hU,fun V hV => he.trans_le (add_le_add ?_ le_rfl)⟩
  exact csInf_le hb ⟨V,hV,rfl⟩

/-- Separation of different labels.
Use disjoint transverse neighborhoods and additivity. -/
theorem Cover.separate_labels (B : G.Cover) {U : Set (G.level 0)}
    (hx : x ∈ Q.region) (hy : y ∈ Q.core) (he : Q.coord a x ≠ Q.coord a y)
    (hu : U ∈ 𝓝 x) (hv : U ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y, B.mass Q a V + B.mass Q a W ≤ B.mass Q a U := by
  obtain ⟨S,T,ho,ht,hs,hT,h⟩ := t2_separation he
  let V := U ∩ Q.coord a ⁻¹' S
  let W := U ∩ Q.coord a ⁻¹' T
  have hi : Disjoint (Q.coord a '' (Q.region ∩ V)) (Q.coord a '' (Q.region ∩ W)) := by
    apply h.mono
    · rintro _ ⟨_,⟨_,_,hp⟩,rfl⟩
      exact hp
    rintro _ ⟨_,⟨_,_,hp⟩,rfl⟩
    exact hp
  refine ⟨V,inter_mem hu ((Q.continuous a hx) (ho.mem_nhds hs)),
    W,inter_mem hv ((Q.continuous a (Q.core_sub hy)) (ht.mem_nhds hT)),?_⟩
  rw [← B.additive Q a hi]
  exact B.monotone Q a (union_subset inter_subset_left inter_subset_left)

/-- Local coincidence at a positive threshold.
A second nearby label would contradict the approximation of the infimum. -/
theorem Cover.heavy_single (hd : 0 < δ)
    (h : B.LocalMass a (fun m => δ ≤ m) x) :
    SingleAt a {y | B.LocalMass a (fun m => δ ≤ m) y} x := by
  obtain ⟨Q,hQ⟩ := Square.nearby x
  obtain ⟨U,hu,hh⟩ := B.almost_min Q a x hd
  refine ⟨Q.d,hQ.1,?_⟩
  filter_upwards [Q.opened.mem_nhds hQ,eventually_eventually_nhds.mpr hu] with y hy hv
  refine ⟨fun he => ?_,fun he => h.same (fun _ _ h' => fun hz => hz.trans h') hQ hy he⟩
  change Q.coord a x = Q.coord a y
  by_contra hn
  obtain ⟨V,hV,W,hW,hl⟩ := B.separate_labels (Q.core_sub hQ) hy hn hu hv
  have hw : δ ≤ B.mass Q a W := he Q hy W hW
  exact (hh V hV).not_ge ((add_le_add le_rfl hw).trans hl)

/-- Small neighborhoods.
A nonempty compact set locally equal to plaques is impossible. -/
theorem Cover.thin (B : G.Cover) (a : Axis) (hx : x ∈ Q.region) (hd : 0 < δ) :
    ∃ U ∈ 𝓝 x, B.mass Q a U < δ := by
  by_contra! h
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  have hp : Monotone (fun m => δ ≤ m) := fun _ _ he => fun h => h.trans he
  have hs := local_of_square hp hx h
  have he := no_compact (B.local_closed a (fun m => δ ≤ m)).isCompact
    (fun _ hi => heavy_single hd hi)
  exact (show {y | B.LocalMass a (fun m => δ ≤ m) y}.Nonempty from ⟨x,hs⟩).ne_empty he

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
