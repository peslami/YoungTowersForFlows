module

public import Flows.Anosov.Records.RecordsSelected

/-! # Predecessors of selected intervals -/

@[expose] public section
open Set MeasureTheory Real
open scoped Function
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l d x : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {m n j K : ℕ} {Z : Set ℝ} {ν : Measure ℝ} {F : ArcPartitions I f l}

/-- Parent records.
Collect eligible predecessors within the given record. -/
def parents (F : ArcPartitions I f l) (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ)
    (d : ℝ) (Z : Set ℝ) (m : ℕ) (Q : ArcCell) : Set (ℕ × ArcCell) :=
  {i | F.Admissible h s d Z i.1 i.2 ∧ m ≤ i.1 ∧ i.2.labels ⊆ Q.labels}

/-- Countable parents.
Use the countable family of partition cells. -/
instance parents_countable : Countable (F.parents h s d Z m Q) := by
  have hh : F.parents h s d Z m Q ⊆ ⋃ n, Prod.mk n '' (F.atBlock n).cells :=
    fun i hi => mem_iUnion.mpr ⟨i.1,i.2,hi.1.1,rfl⟩
  exact (Set.Countable.mono hh (countable_iUnion
    (fun n => (F.atBlock n).finite.countable.image (Prod.mk n)))).to_subtype

/-- Order of the predecessors.
The predecessor occurs no earlier than the admissible record. -/
theorem Admissible.before (hq : F.Admissible h s d Z m Q) (hx : x ∈ Q.labels)
    (hp : F.Precedes h s d j n x) : m ≤ j := by
  have hm : m < n := lt_of_not_ge fun hmn =>
    (not_lt_of_ge hp.1.1.2) (hq.2.2.2 _ hx _ hmn hp.1.1.1)
  refine le_of_not_gt fun hj => hp.2.2.2 m hj hm ?_
  rw [cell,(F.atBlock m).containing_eq hq.1 hx]
  exact hq.2.1

/-- Disjoint predecessor sets.
Separate points by their unique preceding records. -/
theorem parents_disjoint :
    Pairwise (Disjoint on (fun i : F.parents h s d Z m Q => F.earlier h s d Z i.val.1 i.val.2)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨⟨_,hx⟩,_,he⟩ ⟨⟨_,hy⟩,_,hf⟩
  have ht := (he.unique hf).1
  apply hij
  apply Subtype.ext
  exact Prod.ext ht ((F.atBlock i.val.1).unique _ i.property.1.1 _
    (ht.symm ▸ j.property.1.1) x hx hy)

/-- Predecessor cover.
Recover the enlarged set inside the record up to a null set. -/
theorem parents_cover (hq : F.Admissible h s d Z m Q)
    (hs : ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Z → ∃ j n, F.Precedes h s d j n x) :
    (⋃ i : F.parents h s d Z m Q, F.earlier h s d Z i.val.1 i.val.2) =ᵐ[ν] Q.labels ∩ Z := by
  filter_upwards [hs] with x hx
  constructor
  · intro h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact ⟨i.property.2.2 hi.1.2,hi.1.1⟩
  intro hy
  have hi := (F.atBlock m).sub _ hq.1 hy.1
  obtain ⟨j,n,hp⟩ := hx hi hy.2
  obtain ⟨hd,hz⟩ := (F.atBlock j).contains hi
  have ht := hq.before hy.1 hp
  have he : x ∈ F.earlier h s d Z j ((F.atBlock j).containing x) := ⟨⟨hy.2,hz⟩,n,hp⟩
  exact mem_iUnion.mpr ⟨⟨(j,_),of_earlier hd he,ht,F.nested ht hq.1 hd hy.1 hz⟩,he⟩

/-- Distinct times.
At one point the block time determines the parent. -/
theorem parents_injective (hk : 0 < K) :
    InjOn (fun i : F.parents h s d Z m Q => K*i.val.1) {i | x ∈ i.val.2.labels} := by
  intro i hi j hj he
  have ht := Nat.eq_of_mul_eq_mul_left hk he
  apply Subtype.ext
  exact Prod.ext ht ((F.atBlock i.val.1).unique _ i.property.1.1 _
    (ht.symm ▸ j.property.1.1) x hi hj)

/-- Parent scale.
Admissible records have scale above the threshold. -/
theorem Admissible.above (hq : F.Admissible h s d Z m Q) : d < s m Q := by
  obtain ⟨u,hu,_⟩ := hq.2.2.1
  have he := hq.2.2.2 u hu m le_rfl
  rw [cell,(F.atBlock m).containing_eq hq.1 hu] at he
  exact he hq.2.1

/-- Nested parent scales.
Apply the upper comparison to parents sharing a label. -/
theorem Bounds.parents_le {A a C c : ℝ} (hb : F.Bounds h s Z K A a C c)
    (hk : 0 < K) (i : F.parents h s d Z m Q) (hi : x ∈ i.val.2.labels)
    (j : F.parents h s d Z m Q) (hj : x ∈ j.val.2.labels) (ht : K*i.val.1 ≤ K*j.val.1) :
    s j.val.1 j.val.2 ≤ C*exp (-(c*↑(K*j.val.1-K*i.val.1 : ℕ)))*s i.val.1 i.val.2 := by
  have h := Nat.le_of_mul_le_mul_left ht hk
  have h₁ := i.property.1
  have h₂ := j.property.1
  exact (hb _ _ h _ h₁.1 h₁.2.1 h₁.2.2.1 _ h₂.1 (F.nested h h₁.1 h₂.1 hi hj)).2

end Flows.Anosov.Records.ArcPartitions
