module

public import Flows.Anosov.Plante.PlanteStrokes

/-! # Comparing counts under the return -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

/-- Local comparison of pairs.
Use the section transition on a small convex neighborhood. -/
theorem Transverse.local_pairs (d e : G.Transverse) (a : Axis) (n : ℤ)
    (hx : x ∈ d.chart.source) (hy : G.moveInt n x ∈ e.chart.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, a.label (d.chart y) = a.label (d.chart z) →
      a.label (e.chart (G.moveInt n y)) = a.label (e.chart (G.moveInt n z)) := by
  have hz := d.chart.map_source hx
  have h : ∀ᶠ u in 𝓝 (d.chart x), u ∈ d.domain ∧ G.moveInt n (d.point u) ∈ e.chart.source := by
    have h₁ : G.moveInt n (d.point (d.chart x)) ∈ e.chart.source := by
      rwa [show d.point (d.chart x) = _ from d.chart.left_inv hx]
    exact (d.open_domain.eventually_mem hz).and
      (((G.moveInt_continuous n).continuousAt.comp
        (d.point_continuous hz)).eventually (e.chart.open_source.eventually_mem h₁))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,inter_mem (d.chart.open_source.mem_nhds hx)
    ((d.chart.continuousAt hx) (ball_mem_nhds _ hr)),?_⟩
  rintro y ⟨hy',hr'⟩ z ⟨hz',hr''⟩ he
  have ht := (convex_ball (d.chart x) r).mapsTo_lineMap hr' hr''
  have h₂ := d.along_constant e n a he
    (fun _ ht' => (hs (ht ht')).1) (fun _ ht' => (hs (ht ht')).2)
  rw [transition,transition,
    show d.point (d.chart y) = _ from d.chart.left_inv hy',
    show d.point (d.chart z) = _ from d.chart.left_inv hz'] at h₂
  exact h₂

section
open Square
variable (P Q R : G.Square)

/-- Shift of the marking index.
Apply the composition law for the signed iterates. -/
theorem Square.pre_move (a : Axis) (n k : ℕ) :
    G.moveInt (a.step k) x ∈ P.pre a n ↔ x ∈ P.pre a (n+k) := by
  have h : a.step (n+k) = a.step n + a.step k := by
    cases a <;> simp [Axis.step,add_comm]
  simp only [pre,mem_preimage,moveInt_add,h]

/-- Comparison by label separation.
Count distinct labels via the map between squares. -/
theorem Square.count_le (a : Axis) (n k : ℕ) {U V : Set (G.level 0)}
    (h : ∀ x ∈ Q.region, ∀ y ∈ Q.region, x ∈ U → y ∈ U →
      R.coord a (G.moveInt (a.step k) x) = R.coord a (G.moveInt (a.step k) y) →
      Q.coord a x = Q.coord a y)
    (hs : MapsTo (G.moveInt (a.step k)) (Q.region ∩ U) (R.region ∩ V)) :
    P.count Q a (n+k) U ≤ P.count R a n V := by
  let := G.inhabited.to_subtype
  have h₁ (t) (ht : t ∈ P.labels Q a (n+k) U) :
      ∃ x, x ∈ Q.region ∧ x ∈ P.pre a (n+k) ∧ x ∈ U ∧ Q.coord a x = t := by
    obtain ⟨x,⟨hx,hx',hy⟩,he⟩ := ht
    exact ⟨x,hx,hx',hy,he⟩
  choose! f hf using h₁
  let g := fun t => R.coord a (G.moveInt (a.step k) (f t))
  refine ncard_le_ncard_of_injOn g ?_ ?_ (P.labels_finite R a n V)
  · intro t ht
    obtain ⟨h₁,h₂,h₃,_⟩ := hf t ht
    obtain ⟨h₄,h₅⟩ := hs (show f t ∈ Q.region ∩ U from ⟨h₁,h₃⟩)
    exact ⟨_,⟨h₄,(P.pre_move a n k).mpr h₂,h₅⟩,rfl⟩
  intro t ht u hu he
  obtain ⟨h₁,_,h₂,h₃⟩ := hf t ht
  obtain ⟨h₄,_,h₅,h₆⟩ := hf u hu
  exact h₃.symm.trans ((h _ h₁ _ h₄ h₂ h₅ he).trans h₆)

/-- Comparison for an image.
Apply constancy on each source label. -/
theorem Square.count_image_le (a : Axis) (n k : ℕ) {U : Set (G.level 0)}
    (hU : U ⊆ Q.region)
    (h : ∀ x ∈ U, ∀ y ∈ U, Q.coord a x = Q.coord a y →
      R.coord a (G.moveInt (a.step k) x) = R.coord a (G.moveInt (a.step k) y)) :
    P.count R a n (G.moveInt (a.step k) '' U) ≤ P.count Q a (n+k) U := by
  let := G.inhabited.to_subtype
  have h₁ (t) (ht : t ∈ P.labels R a n (G.moveInt (a.step k) '' U)) :
      ∃ x ∈ U, x ∈ P.pre a (n+k) ∧ R.coord a (G.moveInt (a.step k) x) = t := by
    obtain ⟨x,⟨_,hx',⟨y,hy,rfl⟩⟩,he⟩ := ht
    exact ⟨y,hy,(P.pre_move a n k).mp hx',he⟩
  choose! f hf using h₁
  refine ncard_le_ncard_of_injOn (fun t => Q.coord a (f t)) ?_ ?_
    (P.labels_finite Q a (n+k) U)
  · intro t ht
    obtain ⟨h₁,h₂,_⟩ := hf t ht
    exact ⟨_,⟨hU h₁,h₂,h₁⟩,rfl⟩
  intro t ht u hu he
  obtain ⟨h₁,_,h₃⟩ := hf t ht
  obtain ⟨h₄,_,h₆⟩ := hf u hu
  exact h₃.symm.trans ((h _ h₁ _ h₄ he).trans h₆)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
