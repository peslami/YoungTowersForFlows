module

public import Flows.Anosov.Plante.PlanteContraction

/-! # Asymptotic classes of sets locally equal to plaques -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {S : Set (G.level 0)} {x y z : G.level 0}

/-- Local coincidence with a plaque.
Require the selected label equation near the reference point. -/
def SingleAt (a : Axis) (S : Set (G.level 0)) (x : G.level 0) :=
  ∃ d : G.Transverse, x ∈ d.chart.source ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ a.label (d.chart x) = a.label (d.chart y)

/-- Local contraction.
Apply uniform contraction inside a compact coordinate ball. -/
theorem SingleAt.local_contraction (h : SingleAt a S x) :
    ∃ U : Set (G.level 0), IsOpen U ∧ x ∈ U ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ y ∈ S, y ∈ U →
        dist (G.moveInt (a.step n) x) (G.moveInt (a.step n) y) < ε := by
  obtain ⟨d,hx,h⟩ := h
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (d.chart.open_target.mem_nhds (d.chart.map_source hx))
  have hu : ∀ᶠ y in 𝓝 x, y ∈ d.chart.source ∧ d.chart y ∈ closedBall (d.chart x) r ∧
      (y ∈ S ↔ a.label (d.chart x) = a.label (d.chart y)) := by
    filter_upwards [d.chart.open_source.mem_nhds hx,
      (d.chart.continuousAt hx) (closedBall_mem_nhds _ hr),h] with y hy hy' hh
    exact ⟨hy,hy',hh⟩
  obtain ⟨U,hU,ho,hx'⟩ := _root_.mem_nhds_iff.mp hu
  refine ⟨U,ho,hx',fun ε hε => ?_⟩
  filter_upwards [d.contraction a (isCompact_closedBall _ _) hs
    (convex_closedBall _ _) hε] with n hn y hy hy'
  obtain ⟨hy₁,hy₂,hy₃⟩ := hU hy'
  have he := hn _ (mem_closedBall_self hr.le) _ hy₂ (hy₃.mp hy)
  change dist (G.moveInt _ (d.chart.symm (d.chart x)))
    (G.moveInt _ (d.chart.symm (d.chart y))) < ε at he
  rwa [d.chart.left_inv hx,d.chart.left_inv hy₁] at he

/-- Asymptotic relation.
Require convergence of distances to zero along the signed iterates. -/
def Approaches (a : Axis) (x y : G.level 0) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    dist (G.moveInt (a.step n) x) (G.moveInt (a.step n) y) < ε

/-- Reflexivity.
The distance to the same point vanishes. -/
theorem Approaches.refl (a : Axis) (x : G.level 0) : Approaches a x x := by
  intro ε hε
  exact Eventually.of_forall fun n => by rwa [dist_self]

/-- Symmetry.
Interchange the two points in the distance. -/
theorem Approaches.symm (h : Approaches a x y) : Approaches a y x := by
  intro ε hε
  simpa only [dist_comm] using h ε hε

/-- Transitivity.
Apply the triangle inequality at each iterate. -/
theorem Approaches.trans (h : Approaches a x y) (h' : Approaches a y z) :
    Approaches a x z := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with n h₁ h₂
  exact (dist_triangle _ (G.moveInt (a.step n) y) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- Local asymptotic relation.
Apply local contraction to nearby points of the set. -/
theorem SingleAt.near (h : SingleAt a S x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → Approaches a x y := by
  obtain ⟨U,ho,hx,hU⟩ := h.local_contraction
  filter_upwards [ho.mem_nhds hx] with y hy hs ε hε
  filter_upwards [hU ε hε] with n hn
  exact hn _ hs hy

/-- Restriction to a class.
The asymptotic relation holds throughout a relative neighborhood. -/
theorem SingleAt.restrict (h : SingleAt a S y) (hy : Approaches a x y) :
    SingleAt a {z ∈ S | Approaches a x z} y := by
  obtain ⟨d,hd,hh⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [hh,(SingleAt.near (a := a) (S := S) (x := y) ⟨d,hd,hh⟩)] with z hz he
  exact ⟨fun h => hz.mp h.1,fun ht => ⟨hz.mpr ht,hy.trans (he (hz.mpr ht))⟩⟩

/-- Compactness of each class.
Use the relative openness of all other classes. -/
theorem compact_class (hk : IsCompact S) (ha : ∀ y ∈ S, SingleAt a S y) (x : G.level 0) :
    IsCompact {z ∈ S | Approaches a x z} := by
  refine hk.of_isClosed_subset (isOpen_compl_iff.mp ?_) (fun _ h => h.1)
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  by_cases h : y ∈ S
  · filter_upwards [(ha y h).near] with z hz
    exact fun h₁ => hy ⟨h,h₁.2.trans (hz h₁.1).symm⟩
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with z hz
  exact fun h₁ => hz h₁.1

/-- Uniform convergence on a class.
Cover a compact class by finitely many contracting neighborhoods. -/
theorem uniform_class (hk : IsCompact S) (ha : ∀ y ∈ S, SingleAt a S y)
    (x : G.level 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ S, Approaches a x y →
      dist (G.moveInt (a.step n) x) (G.moveInt (a.step n) y) < ε := by
  let C := {z ∈ S | Approaches a x z}
  choose U ho hu hv using fun y : C => (ha _ y.property.1).local_contraction
  obtain ⟨t,ht⟩ := (compact_class hk ha x).elim_finite_subcover U ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hu ⟨y,hy⟩⟩)
  filter_upwards [(eventually_all_finset t).mpr
    (fun y _ => (y.property.2 _ (half_pos hε)).and (hv y _ (half_pos hε)))]
    with n hn y hy h
  obtain ⟨z,hz,h₁⟩ := mem_iUnion₂.mp (ht (show y ∈ C from ⟨hy,h⟩))
  exact (dist_triangle _ (G.moveInt (a.step n) z.val) _).trans_lt
    ((add_lt_add (hn z hz).1 ((hn z hz).2 y hy h₁)).trans_eq (add_halves ε))

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
