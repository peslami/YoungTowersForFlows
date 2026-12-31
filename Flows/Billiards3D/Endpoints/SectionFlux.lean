import Flows.Billiards3D.Endpoints.Chain

/-! # Transport to an intermediate index and normalization in the periodic cell -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z : Orbit T} {n m : ℕ}

/-- Strict inj. -/
theorem strict_inj (hT : T.FiniteHorizon) : InjOn T.F T.MPos := by
  intro x hx y hy he
  have hc {u : E3 × E3} (hu : u ∈ T.MPos) : T.HasCol u :=
    Table.hasCol_of_finiteHorizon hT (Table.M_subset_Omega (Table.MPos_subset_M hu))
  have h := (Table.F_star_F hx (hc hx)).2.2
  rw [he,(Table.F_star_F hy (hc hy)).2.2] at h
  exact (Table.star_star (Table.MPos_subset_M hx)).symm.trans
    ((congrArg T.star h.symm).trans (Table.star_star (Table.MPos_subset_M hy)))

/-- Strict iterate inj. -/
theorem strict_iterate_inj (hT : T.FiniteHorizon) (m : ℕ) : InjOn (T.F^[m]) T.MPos := by
  have hs : MapsTo T.F T.MPos T.MPos := by
    intro x hx
    have hm := Table.MPos_subset_M hx
    exact Table.F_mem_MPos hm (Table.hasCol_of_finiteHorizon hT (Table.M_subset_Omega hm))
  induction m with
  | zero => exact injOn_id _
  | succ m ih =>
    intro x hx y hy he
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at he
    exact strict_inj hT hx hy (ih (hs hx) (hs hy) he)

/-- Chain strict. -/
theorem chain_strict (z : Orbit T) (n : ℕ) : chain z n ⊆ T.MPos := by
  rintro _ ⟨w,_,rfl⟩
  exact w.outgoing 0

/-- Chain on o. -/
theorem chain_onO (z : Orbit T) (n : ℕ) (hm : m ≤ n+1) :
    T.F^[m] '' chain z n ⊆ T.onO (z.ball m) := by
  rintro _ ⟨_,⟨w,h,rfl⟩,rfl⟩
  rw [w.iterate,zero_add,h _ ⟨by omega,by omega⟩]
  exact w.sphere _

/-- Middle measurable. -/
theorem middle_measurable (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (n m : ℕ) : MeasurableSet (T.F^[m] '' chain z n) := by
  exact (chain_measurable hm z n).image_of_measurable_injOn
    (Table.measurable_F.iterate _) ((strict_iterate_inj hT m).mono (chain_strict z n))

/-- Lift orbit. -/
theorem lift_orbit (T : Table) : ∀ᵐ x ∂T.liftMeasure, x ∈ T.MPos := by
  rw [Table.liftMeasure,Measure.ae_sum_iff]
  exact fun a => (Table.ae_outO a).mono fun _ h => h.1

/-- Iterate lift. -/
theorem iterate_lift (hT : T.FiniteHorizon) (m : ℕ)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (T.F^[m] x) ∂T.liftMeasure) = ∫⁻ x, f x ∂T.liftMeasure := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := Table.lintegral_F_lift hT (hf.comp ((Table.measurable_F (T := T)).iterate m))
    simpa only [Function.comp_apply,Function.iterate_succ_apply] using h.trans ih

/-- Wall restrict. -/
theorem wall_restrict {a : Fin T.k × (Fin 3 → ℤ)} {s : Set (E3 × E3)} (hs : MeasurableSet s)
    (ha : s ⊆ T.onO a) (f : E3 × E3 → ℝ≥0∞) :
    (∫⁻ x in s, f x ∂T.outO a) = ∫⁻ x in s, f x ∂T.liftMeasure := by
  rw [← lintegral_indicator hs,← Table.lintegral_onO_lift a,← lintegral_indicator hs]
  exact lintegral_congr fun x => by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem (ha hx)]
    by_cases hy : x ∈ T.onO a <;> simp [hy,hx]

/-- Middle lift. -/
theorem middle_lift (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (n m : ℕ) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in T.F^[m] '' chain z n, f x ∂T.liftMeasure) =
      ∫⁻ x in chain z n, f (T.F^[m] x) ∂T.liftMeasure := by
  have hs := middle_measurable hT hm z n m
  rw [← lintegral_indicator hs,← iterate_lift hT m (hf.indicator hs),
    ← lintegral_indicator (chain_measurable hm z n)]
  refine lintegral_congr_ae ((lift_orbit T).mono fun x hx => ?_)
  dsimp only
  by_cases he : x ∈ chain z n
  · rw [indicator_of_mem he,indicator_of_mem (mem_image_of_mem _ he)]
  have hh : T.F^[m] x ∉ T.F^[m] '' chain z n := by
    rintro ⟨y,hy,hy'⟩
    exact he ((strict_iterate_inj hT m (chain_strict z n hy) hx hy') ▸ hy)
  rw [indicator_of_notMem hh,indicator_of_notMem he]

/-- Middle transfer. -/
theorem middle_transfer (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (h : m ≤ n+1) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in T.F^[m] '' chain z n, f x ∂T.outO (z.ball m)) =
      ∫⁻ x in chain z n, f (T.F^[m] x) ∂T.outO (z.ball 0) := by
  have h₀ : chain z n ⊆ T.onO (z.ball 0) := by
    simpa using chain_onO z n (Nat.zero_le (n+1))
  rw [wall_restrict (middle_measurable hT hm z n m) (chain_onO z n h),
    wall_restrict (chain_measurable hm z n) h₀,middle_lift hT hm z n m hf]

/-- Lifted cell. -/
theorem lifted_cell (a : Fin T.k × (Fin 3 → ℤ)) {s : Set (E3 × E3)}
    (hs : MeasurableSet s) (ha : s ⊆ T.onO a)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, s.indicator f (tshift a.2 x) ∂T.mu) =
      (T.cellMeasure univ)⁻¹ * ∫⁻ x in s, f x ∂T.outO a := by
  rw [Table.lintegral_mu,tsum_eq_single a.1]
  · rw [Table.lintegral_tshift_out (hf.indicator hs),zero_add,lintegral_indicator hs]
  intro i hi
  rw [Table.lintegral_tshift_out (hf.indicator hs),zero_add]
  rw [← lintegral_zero (μ := T.outO (i,a.2))]
  refine lintegral_congr_ae ((Table.ae_outO _).mono fun x hx => ?_)
  exact indicator_of_notMem (fun h => hi (congrArg Prod.fst
    (Table.onO_unique (show x ∈ T.onO (i,a.2) from hx.2) (ha h)))) _

/-- The prescribed lift viewed from a collision in the middle.
Translation uses the lattice label at the middle collision. -/
def liftAt (z : Orbit T) (m : ℕ) (x : E3 × E3) :=
  tshift (z.ball m).2 (flow0 (-offset T) x)
/-- Cell at. -/
def cellAt (z : Orbit T) (m : ℕ) (x : E3 × E3) :=
  flow0 (offset T) (tshift (-(z.ball m).2) x)
/-- Centered chain. -/
def centeredChain (z : Orbit T) (n m : ℕ) :=
  liftAt z m ⁻¹' (T.F^[m] '' chain z n)

/-- Lift at measurable. -/
theorem liftAt_measurable (z : Orbit T) (m : ℕ) : Measurable (liftAt z m) := by
  exact (show Measurable (tshift (z.ball m).2) from by unfold tshift; fun_prop).comp
    (continuous_flow0 _).measurable

/-- Cell at measurable. -/
theorem cellAt_measurable (z : Orbit T) (m : ℕ) : Measurable (cellAt z m) :=
  (continuous_flow0 _).measurable.comp (by unfold tshift; fun_prop)

/-- Centered chain measurable. -/
theorem centeredChain_measurable (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (n m : ℕ) : MeasurableSet (centeredChain z n m) :=
  (liftAt_measurable z m) (middle_measurable hT hm z n m)

/-- Cell at lift at. -/
theorem cellAt_liftAt (z : Orbit T) (m : ℕ) (x : E3 × E3) :
    cellAt z m (liftAt z m x) = x := by
  have he (a : Fin 3 → ℤ) (y : E3 × E3) : tshift (-a) (tshift a y) = y := by
    have h := lattice_sub 0 a
    simp only [zero_sub,lattice_zero] at h
    simp [tshift,h]
  rw [cellAt,liftAt,he,flow0_flow0,neg_add_cancel,flow0_zero']

/-- Transport from the normalized section to one lifted obstacle. -/
theorem centered_transfer (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (z : Orbit T) (h : m ≤ n+1) {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in centeredChain z n m, f x ∂T.muFlat (offset T)) =
      (T.cellMeasure univ)⁻¹ * ∫⁻ x in chain z n,
        f (cellAt z m (T.F^[m] x)) ∂T.outO (z.ball 0) := by
  have hc := centeredChain_measurable hT hm z n m
  have hs := middle_measurable hT hm z n m
  have hg := hf.comp (cellAt_measurable z m)
  have h₁ := lifted_cell (z.ball m) hs (chain_onO z n h) hg
  rw [middle_transfer hT hm z h hg] at h₁
  rw [← lintegral_indicator hc,Table.muFlat_eq (offset_separation hT) (offset_lt hT),
    lintegral_map (hf.indicator hc) (continuous_flow0 _).measurable]
  refine Eq.trans (lintegral_congr ?_) h₁
  intro x
  have he : liftAt z m (flow0 (offset T) x) = tshift (z.ball m).2 x := by
    rw [liftAt,flow0_flow0,add_neg_cancel,flow0_zero']
  rw [← he]
  by_cases hx : flow0 (offset T) x ∈ centeredChain z n m
  · rw [indicator_of_mem hx,indicator_of_mem (show liftAt z m _ ∈ _ from hx),Function.comp_apply,
      cellAt_liftAt]
  rw [indicator_of_notMem hx,indicator_of_notMem (show liftAt z m _ ∉ _ from hx)]

/-- Flux density at any intermediate section index.
The density is normalized by the total outgoing flux of one cell. -/
theorem section_flux (hT : T.FiniteHorizon) (hm : MeasurableSet (realized T))
    (h : m ≤ n+1) {W : E3 × E3 → E3 × E3} (hW : Measurable W)
    (hi : ∀ x ∈ chain z n, W (endpointMap z n x) = x)
    {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in centeredChain z n m, f x ∂T.muFlat (offset T)) =
      (T.cellMeasure univ)⁻¹ * ∫⁻ y in pairs z n,
        ENNReal.ofReal (pairDensity z n (W y)) *
          f (cellAt z m (T.F^[m] (W y))) ∂pairArea z n := by
  rw [centered_transfer hT hm z h hf]
  exact congrArg ((T.cellMeasure univ)⁻¹ * ·)
    (endpoint_flux hm hW hi ((hf.comp (cellAt_measurable z m)).comp
      (Table.measurable_F.iterate m)))

end Flows.Billiards3D.Section.Curvature
