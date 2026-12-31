module

public import Flows.Anosov.Records.RecordsParents

/-! # Measurable labels for preceding records -/

@[expose] public section
open Set MeasureTheory Real
open scoped Function
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l d x : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {m n j K : ℕ} {Z Y : Set ℝ} {ν : Measure ℝ} {F : ArcPartitions I f l}

/-- Origin records.
Restrict the family of predecessors to cells meeting the original set. -/
def origins (F : ArcPartitions I f l) (h : ℕ → ℝ → ℝ) (s : ℕ → ArcCell → ℝ)
    (d : ℝ) (Z Y : Set ℝ) : Set (ℕ × ArcCell) :=
  {i | F.Admissible h s d Y i.1 i.2 ∧ (i.2.labels ∩ Z).Nonempty}

/-- Countable origins.
Use finite partitions at countably many times. -/
instance origins_countable : Countable (F.origins h s d Z Y) := by
  have hh : F.origins h s d Z Y ⊆ ⋃ n, Prod.mk n '' (F.atBlock n).cells :=
    fun i hi => mem_iUnion.mpr ⟨i.1,i.2,hi.1.1,rfl⟩
  exact (Set.Countable.mono hh (countable_iUnion
    (fun n => (F.atBlock n).finite.countable.image (Prod.mk n)))).to_subtype

/-- Initial record.
At time zero the entire interval is available. -/
theorem origin_zero (hi : Z ⊆ I.labels) (hy : Z ⊆ Y) (hz : Z.Nonempty)
    (hd : d < s 0 I) : (0,I) ∈ F.origins h s d Z Y := by
  obtain ⟨x,hx⟩ := hz
  have hq : I ∈ (F.atBlock 0).cells := by rw [F.start]; exact rfl
  have he (u : ℝ) (hu : u ∈ I.labels) : (F.atBlock 0).containing u = I :=
    (F.atBlock 0).containing_eq hq hu
  have hr := F.first_record (h := h) (hi hx)
  rw [cell,he x (hi hx)] at hr
  refine ⟨⟨hq,hr,⟨x,hi hx,hy hx⟩,?_⟩,x,hi hx,hx⟩
  intro u hu j hj _
  obtain rfl := Nat.eq_zero_of_le_zero hj
  rwa [he u hu]

/-- Measurable label assignment.
Extend the assignment using a fixed label. -/
theorem assign {J : Type} [Countable J] (D : J → Set ℝ) (j₀ : J)
    (hm : ∀ j, MeasurableSet (D j)) (hd : Pairwise (Disjoint on D)) :
    ∃ p : ℝ → J, (∀ j, MeasurableSet (p ⁻¹' {j})) ∧ ∀ j, ∀ x ∈ D j, p x = j := by
  classical
  let p (x : ℝ) := if h : ∃ j, x ∈ D j then h.choose else j₀
  have hp (i : J) (x : ℝ) (hx : x ∈ D i) : p x = i := by
    have h : ∃ j, x ∈ D j := ⟨i,hx⟩
    rw [show p x = h.choose from dite_eq_left h]
    exact by_contra fun hi => Set.disjoint_left.mp (hd hi) h.choose_spec hx
  refine ⟨p,?_,hp⟩
  intro i
  have he : p ⁻¹' {i} = D i ∪ (⋃ j, D j)ᶜ ∩ {x | j₀ = i} := by
    ext x
    by_cases h : ∃ j, x ∈ D j
    · obtain ⟨j,hj⟩ := h
      refine ⟨fun hi => Or.inl ?_,?_⟩
      · rw [← show p x = i from hi,hp j x hj]
        exact hj
      rintro (hi|⟨hn,_⟩)
      · exact hp i x hi
      exact False.elim (hn (mem_iUnion.mpr ⟨j,hj⟩))
    have hn (j : J) : x ∉ D j := fun hx => h ⟨j,hx⟩
    simp [p,hn]
  rw [he]
  exact (hm i).union ((MeasurableSet.iUnion hm).compl.inter (by by_cases h : j₀ = i <;> simp [h]))

/-- Disjoint origins.
A point determines at most one preceding record. -/
theorem origins_disjoint :
    Pairwise (Disjoint on (fun i : F.origins h s d Z Y => F.earlier h s d Y i.val.1 i.val.2)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨⟨_,hx⟩,_,he⟩ ⟨⟨_,hy⟩,_,hf⟩
  have ht := (he.unique hf).1
  apply hij
  apply Subtype.ext
  exact Prod.ext ht ((F.atBlock i.val.1).unique _ i.property.1.1 _
    (ht.symm ▸ j.property.1.1) x hx hy)

/-- Origin labels.
Choose the preceding record almost everywhere on the original set. -/
theorem origin_label (hi : Z ⊆ I.labels) (hy : Z ⊆ Y) (hz : Z.Nonempty)
    (hd : d < s 0 I) (hm : MeasurableSet Y)
    (hs : ∀ᵐ x ∂ν, x ∈ I.labels → x ∈ Y → ∃ j n, F.Precedes h s d j n x) :
    ∃ p : ℝ → F.origins h s d Z Y, (∀ j, MeasurableSet (p ⁻¹' {j})) ∧
      ∀ᵐ x ∂ν, x ∈ Z → x ∈ F.earlier h s d Y (p x).val.1 (p x).val.2 := by
  obtain ⟨p,hp,g⟩ := assign
    (fun i : F.origins h s d Z Y => F.earlier h s d Y i.val.1 i.val.2)
    ⟨(0,I),origin_zero hi hy hz hd⟩ (fun _ => F.earlier_measurable hm) origins_disjoint
  refine ⟨p,hp,?_⟩
  filter_upwards [hs] with x hx
  intro hZ
  obtain ⟨j,n,hp'⟩ := hx (hi hZ) (hy hZ)
  obtain ⟨hc,he⟩ := (F.atBlock j).contains (hi hZ)
  have hw : x ∈ F.earlier h s d Y j ((F.atBlock j).containing x) :=
    ⟨⟨hy hZ,he⟩,n,hp'⟩
  let i : F.origins h s d Z Y := ⟨(j,_),of_earlier hc hw,x,he,hZ⟩
  rw [g i x hw]
  exact hw

end Flows.Anosov.Records.ArcPartitions
