module

public import Flows.Anosov.Sections.SectionDiskReturn
public import Flows.Anosov.Passages.TransverseShiftHeight

/-! # Mass in translated disk coordinates -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m : Measure (ℝ × ℝ)}
    {D : Set (ℝ × ℝ)} {U : Passage.Box A} {S : Set Coordinates}

/-- In any injective representation by disk points and
elapsed time, Borel sets have their full product mass. A Borel extension
of the realization outside the given set suffices. -/
theorem disk_mass (hi : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (hs : MeasurableSet S)
    (hd : ∀ z ∈ S, z.1 ∈ closedBall (0:ℝ × ℝ) (2*U.r))
    {F : Coordinates → M} (hf : Measurable F) (hj : InjOn F S)
    (he : ∀ z ∈ S, F z = A.act z.2 (disk U.b z.1)) :
    (m.prod volume) S = μ (F '' S) := by
  let _ := A.compact
  apply slices_mass _ _ U.pos hs hf hj measurable_snd
  intro V hV hm t ht
  let g := fun _ : ℝ × ℝ => -t
  have hg : Measurable g := measurable_const
  have hu : shiftHeight g '' V ⊆ U.b.target := by
    rintro _ ⟨z,hz,rfl⟩
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le (hd z (hV hz)) ?_
    change dist (z.2 + -t) (0:ℝ) ≤ 2*U.r
    rw [Real.dist_eq,sub_zero,← sub_eq_add_neg,abs_sub_comm]
    linarith [ht z hz,U.pos]
  have hM := shifted_meas hg hm
  have heq : F '' V = A.act t '' (U.b.symm '' (shiftHeight g '' V)) := by
    rw [image_image,image_image]
    apply image_congr
    intro z hz
    have hh := hu (mem_image_of_mem (shiftHeight g) hz)
    rw [he _ (hV hz)]
    change _ = A.act t (U.b.symm (z.1,z.2 + -t))
    rw [U.adapted.2.2.2.1 _ _ hh]
    change _ = A.act t (A.act (z.2 + -t) (disk U.b z.1))
    rw [A.add,show t+(z.2 + -t) = z.2 by ring]
  rw [heq,(image_act (hv t) (image_meas U.b.symm hu hM)).2,hi _ hu hM,shifted_mass m hg hm]

/-- A Borel shift of the origins leaves the same
product mass on any domain where the realization is injective. -/
theorem shifted_disk_mass (hi : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (hs : MeasurableSet S)
    (hd : ∀ z ∈ S, z.1 ∈ closedBall (0:ℝ × ℝ) (2*U.r))
    {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {F : Coordinates → M} (hf : Measurable F) (hj : InjOn F S)
    (he : ∀ z ∈ S, F z = A.act z.2 (A.act (g z.1) (disk U.b z.1))) :
    (m.prod volume) S = μ (F '' S) := by
  let G := F ∘ shiftHeight (-g)
  have hG : Measurable G := hf.comp
    (measurable_fst.prodMk (measurable_snd.add (hg.neg.comp measurable_fst)))
  have h₀ (z) : G (shiftHeight g z) = F z := by simp [G,shiftHeight]
  have h₁ : InjOn G (shiftHeight g '' S) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ hh
    rw [h₀,h₀] at hh
    exact congrArg _ (hj hz hw hh)
  have h₂ : G '' (shiftHeight g '' S) = F '' S := by
    rw [image_image]
    exact image_congr fun z _ => h₀ z
  rw [← shifted_mass m hg hs,← h₂]
  apply disk_mass hi hv (shifted_meas hg hs) _ hG h₁
  · rintro _ ⟨z,hz,rfl⟩
    rw [h₀,he z hz,A.add]
    rfl
  rintro _ ⟨z,hz,rfl⟩
  exact hd z hz

omit [MeasurableSpace M] [BorelSpace M] in
/-- Two half-open first-return intervals have disjoint
realizations unless both labels and elapsed times coincide. -/
theorem roof_inj {X : Type} {P : Set X} {d : X → M} {τ : X → ℝ} {B : Set M}
    (hi : InjOn d P)
    (h : ∀ z ∈ P, d z ∈ B ∧ A.FirstPositive B (d z) (τ z)) :
    InjOn (fun z : X × ℝ => A.act z.2 (d z.1))
      {z | z.1 ∈ P ∧ 0 ≤ z.2 ∧ z.2 < τ z.1} := by
  rintro ⟨x,s⟩ ⟨hx,hs,hs'⟩ ⟨y,t⟩ ⟨hy,ht,ht'⟩ he
  change A.act s (d x) = A.act t (d y) at he
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  change s < τ x at hs'
  change t < τ y at ht'
  have hh (x y : X) (hx : x ∈ P) (hy : y ∈ P) (s t : ℝ) (ht : 0 ≤ t)
      (hs : s < τ x) (he : A.act s (d x) = A.act t (d y)) : s ≤ t := by
    by_contra! hh
    apply (h x hx).2.2.2 (-t+s) ⟨by linarith,by linarith⟩
    rw [← A.add,he,A.add,neg_add_cancel,A.zero]
    exact (h y hy).1
  have hst := le_antisymm (hh x y hx hy s t ht hs' he) (hh y x hy hx t s hs ht' he.symm)
  subst t
  have he' := congrArg (A.act (-s)) he
  rw [A.add,A.add,neg_add_cancel,A.zero,A.zero] at he'
  exact Prod.ext (hi hx hy he') rfl


end Flows.Anosov.Flow
