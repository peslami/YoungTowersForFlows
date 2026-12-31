module

public import Flows.Anosov.Plante.PlanteSquare
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Counting labels of preimages of a central plaque -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {S : Set (G.level 0)} {x y z : G.level 0}

section
open Square

variable (P Q : G.Square)

/-- Marked set.
Take the preimage of the central plaque by a signed return iterate. -/
def Square.pre (a : Axis) (n : ℕ) := G.moveInt (a.step n) ⁻¹' P.plaque a

/-- Closedness of the marked set.
Apply continuity of the return iterate. -/
theorem Square.pre_closed (a : Axis) (n : ℕ) : IsClosed (P.pre a n) :=
  (P.plaque_closed a).preimage (G.moveInt_continuous _)

/-- Local constancy of marked labels.
Transfer the central label by the inverse iterate. -/
theorem Square.pre_label (a : Axis) (n : ℕ) (hx : x ∈ Q.region) (hy : x ∈ P.pre a n) :
    ∀ᶠ y in 𝓝 x, y ∈ P.pre a n → Q.coord a x = Q.coord a y := by
  have h := P.d.local_label Q.d a (-(a.step n)) (x := G.moveInt (a.step n) x)
    hy.1.1 (by rw [moveInt_add,neg_add_cancel,moveInt_zero]; exact hx.1)
  filter_upwards [(G.moveInt_continuous _).continuousAt.eventually h] with y h₁ h₂
  have he := h₁ (hy.2.trans h₂.2.symm)
  simpa only [moveInt_add,neg_add_cancel,moveInt_zero,coord] using he

/-- Marked labels.
Collect the labels of marked points in a subset of the square. -/
def Square.labels (a : Axis) (n : ℕ) (S : Set (G.level 0)) :=
  Q.coord a '' {x ∈ Q.region | x ∈ P.pre a n ∧ x ∈ S}

/-- Label count.
Count each marked label once. -/
def Square.count (a : Axis) (n : ℕ) (S : Set (G.level 0)) :=
  (P.labels Q a n S).ncard

/-- Finiteness of marked labels.
Use compactness and local constancy on the marked set. -/
theorem Square.labels_finite (a : Axis) (n : ℕ) (S : Set (G.level 0)) :
    (P.labels Q a n S).Finite := by
  let K := Q.region ∩ P.pre a n
  have hk : IsCompact K := Q.compact.inter_right (P.pre_closed a n)
  choose U hU ho hx using fun x : K =>
    _root_.mem_nhds_iff.mp (P.pre_label Q a n x.property.1 x.property.2)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine (s.finite_toSet.image (fun x : K => Q.coord a x.val)).subset ?_
  rintro _ ⟨x,⟨h₁,h₂,_⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hs (show x ∈ K from ⟨h₁,h₂⟩))
  exact ⟨y,hy,hU y he h₂⟩

/-- Monotonicity of the label set.
Retain each witness in the larger set. -/
theorem Square.labels_mono {U V : Set (G.level 0)} (a : Axis) (n : ℕ) (h : U ⊆ V) :
    P.labels Q a n U ⊆ P.labels Q a n V :=
  image_mono fun _ h₁ => ⟨h₁.1,h₁.2.1,h h₁.2.2⟩

/-- Monotonicity of the count.
Use finiteness of the larger label set. -/
theorem Square.count_mono {U V : Set (G.level 0)} (a : Axis) (n : ℕ) (h : U ⊆ V) :
    P.count Q a n U ≤ P.count Q a n V :=
  ncard_le_ncard (P.labels_mono Q a n h) (P.labels_finite Q a n V)

/-- Cover bound.
Bound the marked labels by the union of those in the covering sets. -/
theorem Square.count_cover (a : Axis) (n : ℕ) {ι' : Type} (t : Finset ι')
    (U : ι' → Set (G.level 0)) (h : Q.region ⊆ ⋃ i ∈ t, U i) :
    P.count Q a n univ ≤ ∑ i ∈ t, P.count Q a n (U i) := by
  let B := fun i => P.labels Q a n (U i)
  have hb : (⋃ i ∈ t, B i).Finite := t.finite_toSet.biUnion (fun i _ => P.labels_finite Q a n _)
  refine (ncard_le_ncard ?_ hb).trans (t.set_ncard_biUnion_le B)
  rintro _ ⟨x,⟨hx,he,_⟩,rfl⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (h hx)
  exact mem_iUnion₂.mpr ⟨i,hi,x,⟨hx,he,hu⟩,rfl⟩

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
