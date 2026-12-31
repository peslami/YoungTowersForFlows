module

public import Flows.Anosov.Sections.SectionDiskReturn
public import Flows.Anosov.Visits.VisitsInvariant

/-! # Full measure of the first-return suspension -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {B : Set M} {r : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Forward invariance on a common positive time interval
gives forward invariance at every nonnegative time. -/
theorem forward_all (hr : 0 < r) (h : ∀ t ∈ Icc 0 r, MapsTo (A.act t) B B) :
    ∀ t : ℝ, 0 ≤ t → MapsTo (A.act t) B B := by
  have hh (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : t ≤ n*r) : MapsTo (A.act t) B B := by
    induction n generalizing t with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hn
      rw [le_antisymm hn ht]
      intro z hz
      rwa [A.zero]
    | succ n ih =>
      rcases le_total t r with h₁|h₁
      · exact h t ⟨ht,h₁⟩
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      intro z hz
      have hv := h r (right_mem_Icc.mpr hr.le)
        (ih (t-r) (sub_nonneg.mpr h₁) (by linarith) hz)
      rwa [A.add,add_sub_cancel] at hv
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
  exact hh n t ht ((div_lt_iff₀ hr).mp hn).le

omit [BorelSpace M] in
/-- A measurable forward invariant set of positive mass
has full measure under the elapsed-time ergodicity hypothesis. -/
theorem forward_full (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hm : MeasurableSet B) (hp : μ B ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → MapsTo (A.act t) B B) : μ Bᶜ = 0 := by
  refine (he B hm.nullMeasurableSet ?_).resolve_left hp
  intro t
  have hh (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ x ∂μ, A.act s x ∈ B ↔ x ∈ B := by
    have heq : B =ᵐ[μ] A.act s ⁻¹' B :=
      ae_eq_of_subset_of_measure_ge (h s hs).subset_preimage
        ((hv s).measure_preimage hm.nullMeasurableSet).le hm.nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [heq] with x hx using hx.symm
  rcases le_total 0 t with ht|ht
  · exact hh t ht
  filter_upwards [(hv t).quasiMeasurePreserving.ae (hh (-t) (neg_nonneg.mpr ht))] with x hx
  rw [A.add,neg_add_cancel,A.zero] at hx
  exact hx.symm

variable {X : Type} {P : Set X} {d : X → M} {τ : X → ℝ} {G : X → X}

/-- The half-open fibers of the first return. -/
def tower (P : Set X) (τ : X → ℝ) : Set (X × ℝ) :=
  {z | z.1 ∈ P ∧ 0 ≤ z.2 ∧ z.2 < τ z.1}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A step of length at most the common lower bound meets
at most one upper face. At equality the next elapsed time is zero. -/
theorem tower_forward (hr : 0 < r) (hl : ∀ z ∈ P, r ≤ τ z)
    (hg : MapsTo G P P) (he : ∀ z ∈ P, A.act (τ z) (d z) = d (G z))
    {F : X × ℝ → M} (hf : ∀ z ∈ tower P τ, F z = A.act z.2 (d z.1)) :
    ∀ t : ℝ, 0 ≤ t → MapsTo (A.act t) (F '' tower P τ) (F '' tower P τ) := by
  apply forward_all hr
  intro t ht
  rintro _ ⟨⟨x,s⟩,hx,rfl⟩
  rw [hf _ hx,A.add]
  change x ∈ P ∧ 0 ≤ s ∧ s < τ x at hx
  rcases lt_or_ge (t+s) (τ x) with h₁|h₁
  · have hh : (x,t+s) ∈ tower P τ := ⟨hx.1,add_nonneg ht.1 hx.2.1,h₁⟩
    exact ⟨_,hh,hf _ hh⟩
  have h₂ := hg hx.1
  have h₃ : t+s-τ x < τ (G x) := by linarith [ht.2,hx.2.2,hl _ h₂]
  have hh : (G x,t+s-τ x) ∈ tower P τ := ⟨h₂,sub_nonneg.mpr h₁,h₃⟩
  refine ⟨_,hh,?_⟩
  rw [hf _ hh]
  change A.act (t+s-τ x) (d (G x)) = A.act (t+s) (d x)
  rw [← he x hx.1,A.add,sub_add_cancel]

variable [MeasurableSpace X]

/-- The domain of the tower is Borel. -/
theorem tower_measurable (hp : MeasurableSet P) (ht : Measurable τ) :
    MeasurableSet (tower P τ) :=
  (measurable_fst hp).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (ht.comp measurable_fst)))

/-- Restrict a full domain to labels admitting every forward
iterate. The restriction still has full measure. -/
theorem forward_domain {ν : Measure X} (hg : MeasurePreserving G ν ν)
    (hp : MeasurableSet P) (ha : ∀ᵐ x ∂ν, x ∈ P) :
    ∃ Q ⊆ P, MeasurableSet Q ∧ (∀ᵐ x ∂ν, x ∈ Q) ∧ MapsTo G Q Q := by
  let Q := ⋂ n : ℕ, G^[n] ⁻¹' P
  refine ⟨Q,?_,MeasurableSet.iInter fun n => (hg.iterate n).measurable hp,?_,?_⟩
  · exact fun x hx => mem_iInter.mp hx 0
  · change ∀ᵐ x ∂ν, x ∈ ⋂ n : ℕ, G^[n] ⁻¹' P
    simp only [mem_iInter,mem_preimage,ae_all_iff]
    exact fun n => (hg.iterate n).quasiMeasurePreserving.ae ha
  intro x hx
  exact mem_iInter.mpr fun n => mem_iInter.mp hx (n+1)

/-- A realization with the product mass identity has
full image under ergodicity, using only forward invariance. -/
theorem tower_full [StandardBorelSpace X]
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hp : MeasurableSet P) (ht : Measurable τ)
    {ν : Measure X} (hn : ν P ≠ 0)
    (hr : 0 < r) (hl : ∀ z ∈ P, r ≤ τ z)
    (hg : MapsTo G P P) (ha : ∀ z ∈ P, A.act (τ z) (d z) = d (G z))
    {F : X × ℝ → M} (hm : Measurable F) (hj : InjOn F (tower P τ))
    (hf : ∀ z ∈ tower P τ, F z = A.act z.2 (d z.1))
    (hi : (ν.prod volume) (tower P τ) = μ (F '' tower P τ)) :
    μ (F '' tower P τ)ᶜ = 0 := by
  let _ := A.compact
  refine forward_full hv he ((tower_measurable hp ht).image_of_measurable_injOn hm hj)
    ?_ (tower_forward hr hl hg ha hf)
  rw [← hi]
  have hs : P ×ˢ Ico (0:ℝ) r ⊆ tower P τ :=
    fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (hl z.1 hz.1)⟩
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.prod_prod,Real.volume_Ico,sub_zero]
  exact pos_of_ne_zero (mul_ne_zero hn (ENNReal.ofReal_ne_zero_iff.mpr hr))

/-- An injective Borel realization on a full domain
with the mass identity admits a measurable inverse up to null sets. -/
theorem realization_inverse {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Y] [StandardBorelSpace Y] [MeasurableSpace.CountablySeparated Z]
    {S : Set Y} {F : Y → Z} {ν : Measure Y} {σ : Measure Z}
    (hs : MeasurableSet S) (hf : Measurable F) (hi : InjOn F S)
    (hc : σ (F '' S)ᶜ = 0)
    (h : ∀ E ⊆ S, MeasurableSet E → ν E = σ (F '' E)) :
    MeasurePreserving F (ν.restrict S) σ ∧
    ∃ G : Z → Y, MeasurePreserving G σ (ν.restrict S) ∧
      G ∘ F =ᵐ[ν.restrict S] id ∧ F ∘ G =ᵐ[σ] id := by
  have ha : ∀ᵐ z ∂σ, z ∈ F '' S := ae_iff.mpr hc
  have hp : MeasurePreserving F (ν.restrict S) σ := by
    refine ⟨hf,?_⟩
    ext V hv
    rw [Measure.map_apply hf hv,Measure.restrict_apply (hf hv),
      h _ inter_subset_right ((hf hv).inter hs)]
    apply measure_congr
    filter_upwards [ha] with z hz
    rw [image_preimage_inter]
    simp [hz]
  let _ := hs.standardBorel
  have he : MeasurableEmbedding (fun x : S => F x) :=
    (hf.comp measurable_subtype_coe).measurableEmbedding hi.injective
  obtain ⟨G,hg,hG⟩ := he.exists_measurable_extend
    (measurable_subtype_coe : Measurable ((↑) : S → Y)) (fun _ => inferInstance)
  have hl (x : Y) (hx : x ∈ S) : G (F x) = x := congrFun hG ⟨x,hx⟩
  have hl' : G ∘ F =ᵐ[ν.restrict S] id := (ae_restrict_mem hs).mono hl
  refine ⟨hp,G,⟨hg,?_⟩,hl',?_⟩
  · rw [← hp.map_eq,Measure.map_map hg hf,Measure.map_congr hl',Measure.map_id]
  filter_upwards [ha] with z hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact congrArg F (hl x hx)


end Flows.Anosov.Flow
