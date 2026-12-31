module

public import Flows.Anosov.Sections.SectionTube
public import Flows.Anosov.Sections.SectionFirstOrigins
public import Flows.Anosov.Passages.TransverseDiskTransfer
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Mass of disjoint visit intervals -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology Function
noncomputable section
namespace Flows.Anosov.Flow
open Adapted Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {m : Measure (ℝ × ℝ)}

/-- Add the mass identities for disjoint Borel time intervals.
The labels in each piece are assigned a single common time. -/
theorem slices_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    {D : Set X} {F : X → Y} {τ : X → ℝ} {r : ℝ}
    (ν : Measure X) (σ : Measure Y) (hr : 0 < r)
    (hd : MeasurableSet D) (hf : Measurable F) (hi : InjOn F D) (ht : Measurable τ)
    (h : ∀ S ⊆ D, MeasurableSet S → ∀ t : ℝ,
      (∀ z ∈ S, |t - τ z| ≤ r) → ν S = σ (F '' S)) :
    ν D = σ (F '' D) := by
  let k : X → ℤ := fun z => ⌊τ z / r⌋
  have hk : Measurable k := (Int.floor_mono (R := ℝ)).measurable.comp (ht.div_const r)
  let E : ℤ → Set X := fun n => D ∩ k ⁻¹' {n}
  have he (n) : E n ⊆ D := inter_subset_left
  have hm (n) : MeasurableSet (E n) := hd.inter (hk (measurableSet_singleton n))
  have hp : Pairwise (Disjoint on E) := by
    intro i j hij
    exact disjoint_left.mpr fun z hz hz' =>
      hij ((show k z = i from hz.2).symm.trans hz'.2)
  have hp' : Pairwise (Disjoint on fun i => F '' E i) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have hyx := hi (he j hy) (he i hx) heq
    exact disjoint_left.mp (hp hij) hx (hyx ▸ hy)
  have hu : D = ⋃ n, E n := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨k x,hx,rfl⟩,fun hx => iUnion_subset he hx⟩
  rw [hu,image_iUnion,measure_iUnion hp hm,measure_iUnion hp'
    (fun n => (hm n).image_of_measurable_injOn hf (hi.mono (he n)))]
  apply tsum_congr
  intro n
  refine h _ (he n) (hm n) (n*r) ?_
  intro z hz
  have heq : ⌊τ z / r⌋ = n := hz.2
  subst n
  have hl := (le_div_iff₀ hr).mp (Int.floor_le (τ z / r))
  have hu' := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (τ z / r))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {D : Set (ℝ × ℝ)} {τ : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ × ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The label is unchanged by a short change of height. -/
theorem near_label (U : Passage.Box A) {z : ℝ × ℝ} {s : ℝ}
    (hz : z ∈ closedBall (0:ℝ × ℝ) (2*U.r)) (hs : |s| ≤ U.r) :
    A.act s (disk U.b z) ∈ U.outerBox ∧ U.b (A.act s (disk U.b z)) = (z,s) := by
  have hc : (z,s) ∈ closedBall (0:Coordinates) (2*U.r) := by
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le hz ?_
    change dist s (0:ℝ) ≤ 2*U.r
    rw [Real.dist_eq,sub_zero]
    linarith [U.pos]
  have he : A.act s (disk U.b z) = U.b.symm (z,s) :=
    (U.adapted.2.2.2.1 _ _ (U.outer hc)).symm
  rw [he]
  have hi := U.b.right_inv (U.outer hc)
  exact ⟨⟨U.b.map_target (U.outer hc),show U.b (U.b.symm (z,s)) ∈ _ by rwa [hi]⟩,hi⟩

/-- Transverse invariance for injective visits at Borel
times, with no upper bound on the visiting time. -/
theorem visit_mass (U : Passage.Box A) (hu : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hd : MeasurableSet D) (hf : Measurable F) (hi : InjOn F D) (ht : Measurable τ)
    (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r))
    (he : ∀ z ∈ D, F z ∈ closedBall (0:ℝ × ℝ) (2*U.r) ∧
      A.act (τ z) (disk U.b z) = disk U.b (F z)) :
    m D = m (F '' D) := by
  apply slices_mass m m U.pos hd hf hi ht
  intro S hS hM t hc
  refine disk_transfer U U hu hu (hv t) hM (hM.image_of_measurable_injOn hf (hi.mono hS))
    (hi.mono hS) ?_
  intro z hz
  have h₁ := near_label U (hs (hS hz)) (s := 0) (by simpa using U.pos.le)
  rw [A.zero] at h₁
  obtain ⟨hz',he'⟩ := he z (hS hz)
  have h₂ := near_label U hz' (hc z hz)
  rw [← he',A.add,sub_add_cancel] at h₂
  exact ⟨h₁.1,h₁.2,h₂.1,congrArg Prod.fst h₂.2⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- First visits on a section are injective on their domain,
including orbits with a period. -/
theorem first_inj {X : Type} {P : Set X} {d : X → M} {G : X → X} {u : X → ℝ}
    {S : Set M} (hi : InjOn d P)
    (he : ∀ z ∈ P, d z ∈ S ∧ A.FirstPositive S (d z) (u z) ∧
      A.act (u z) (d z) = d (G z)) : InjOn G P := by
  intro x hx y hy h
  obtain ⟨hx',ht,hx''⟩ := he x hx
  obtain ⟨hy',hs,hy''⟩ := he y hy
  rw [h] at hx''
  have hz : d (G y) ∈ S := hy'' ▸ hs.2.1
  have hq := ((first_reverse hx' hz hx'').mp ht).unique ((first_reverse hy' hz hy'').mp hs)
  apply hi hx hy
  have h₁ := congrArg (A.act (-u y)) (hx''.trans hy''.symm)
  rwa [hq,A.add,A.add,neg_add_cancel,A.zero,A.zero] at h₁

/-- A measurable map preserving mass on images of Borel subsets
of a full domain preserves a finite measure. -/
theorem preserving_of_image {X : Type} [MeasurableSpace X] {P : Set X}
    {ν : Measure X} [IsFiniteMeasure ν] {G : X → X}
    (hg : Measurable G) (hp : MeasurableSet P) (hd : ∀ᵐ x ∂ν, x ∈ P)
    (h : ∀ S ⊆ P, MeasurableSet S → ν S = ν (G '' S)) :
    MeasurePreserving G ν ν := by
  refine ⟨hg,?_⟩
  have hle : ν.map G ≤ ν := by
    apply Measure.le_iff.mpr
    intro S hs
    rw [Measure.map_apply hg hs]
    have he : G ⁻¹' S =ᵐ[ν] (G ⁻¹' S) ∩ P := by
      filter_upwards [hd] with x hx
      simp [hx]
    rw [measure_congr he,h _ inter_subset_right ((hg hs).inter hp)]
    exact measure_mono (image_subset_iff.mpr inter_subset_left)
  exact Measure.eq_of_le_of_measure_univ_eq hle (by rw [Measure.map_apply hg MeasurableSet.univ,
    preimage_univ])

/-- First visits preserve the transverse measure of the
disk. Any measurable extension off the returning set gives the same result. -/
theorem first_preserving [IsFiniteMeasure m] (U : Passage.Box A) (hu : InBox μ U.b m)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hf : Measurable F) (ht : Measurable τ)
    (hs : D ⊆ closedBall (0:ℝ × ℝ) (2*U.r))
    {P : Set (ℝ × ℝ)} (hp : MeasurableSet P) (hP : P ⊆ D)
    (ha : ∀ᵐ z ∂m.restrict D, z ∈ P)
    (he : ∀ z ∈ P, F z ∈ D ∧
      A.FirstPositive (disk U.b '' D) (disk U.b z) (τ z) ∧
      A.act (τ z) (disk U.b z) = disk U.b (F z)) :
    MeasurePreserving F (m.restrict D) (m.restrict D) := by
  have h₀ (z) (hz : z ∈ P) : U.b (disk U.b z) = (z,0) := by
    have hh := (near_label U (hs (hP hz)) (s := 0) (by simpa using U.pos.le)).2
    rwa [A.zero] at hh
  have hi : InjOn (disk U.b) P := by
    intro x hx y hy h
    have hh := congrArg U.b h
    rw [h₀ x hx,h₀ y hy] at hh
    exact congrArg Prod.fst hh
  have hj : InjOn F P := first_inj (A := A) (u := τ) (S := disk U.b '' D) hi
    (fun z hz => ⟨mem_image_of_mem _ (hP hz),(he z hz).2⟩)
  apply preserving_of_image hf hp ha
  intro S hS hm
  have h₁ : F '' S ⊆ D := image_subset_iff.mpr fun z hz => (he z (hS hz)).1
  rw [Measure.restrict_apply hm,inter_eq_self_of_subset_left (hS.trans hP),
    Measure.restrict_apply (hm.image_of_measurable_injOn hf (hj.mono hS)),
    inter_eq_self_of_subset_left h₁]
  exact visit_mass U hu hv hm hf (hj.mono hS) ht ((hS.trans hP).trans hs)
    (fun z hz => ⟨hs (he z (hS hz)).1,(he z (hS hz)).2.2⟩)


end Flows.Anosov.Flow
