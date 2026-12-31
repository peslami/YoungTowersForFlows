import Flows.Billiards3D.Tangencies.Flux

/-! # Retaining the tested segment in line space
The finite-obstacle estimate adapts Exchange.Flux, with the original
restriction and the actual mark kept in the integrand.
-/
open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w : Orbit T} {s : ℝ}
local notation "X" => E3 × E3

open Table

/-- A clamped time parameter makes this an open test in initial state and length. -/
def closeFlight (b : Label T) (s : ℝ) : Set X :=
  {x | ∃ t : ℝ, ‖x.1 + min (max 0 t) (T.tau1 x) • x.2 - T.ctr b.1 b.2‖^2 -
    T.radius b.1^2 < s}

set_option maxHeartbeats 800000 in
theorem closeFlight_meas (b : Label T) (s : ℝ) : MeasurableSet (closeFlight b s) := by
  let S : Set ((X) × ℝ) := {p | ∃ t : ℝ, ‖p.1.1 + min (max 0 t) p.2 • p.1.2 -
    T.ctr b.1 b.2‖^2 - T.radius b.1^2 < s}
  have ho : IsOpen S := by
    simp only [S,ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (by fun_prop) continuous_const
  change MeasurableSet ((fun x : X => (x,T.tau1 x)) ⁻¹' S)
  exact ho.measurableSet.preimage (measurable_id.prodMk measurable_tau1)

theorem closeFlight_iff {b : Label T} (w : Orbit T) (i : ℤ) :
    w.col i ∈ closeFlight b s ↔ ∃ t ∈ Icc 0 (w.length i),
      ‖w.q i + t • w.v i - T.ctr b.1 b.2‖^2 - T.radius b.1^2 < s := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨min (max 0 t) (w.length i),⟨le_min (le_max_left _ _) (w.length_pos i).le,
      min_le_right _ _⟩,h⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨t,?_⟩
    change ‖w.q i + min (max 0 t) (w.length i) • w.v i - _‖^2 - _ < _
    rwa [max_eq_right ht.1,min_eq_left ht.2]

def testedLines (T : Table) (i : Fin T.k) (b : Label T) (s : ℝ) (U : Set X) : Set X :=
  meets (T.ctr i 0) (T.radius i) ∩
  (exitAt (T.ctr i 0) (T.radius i) ⁻¹'
    (flow0 (offset T) ⁻¹' (flightBad T s ∩ U) ∩ closeFlight b s) ∩
    {y | |tanH (T.ctr b.1 b.2) (T.radius b.1) y| < s})

theorem testedLines_meas (hT : T.FiniteHorizon) (i : Fin T.k) (b : Label T) (s : ℝ)
    {U : Set X} (hU : MeasurableSet U) : MeasurableSet (testedLines T i b s U) :=
  measurableSet_meets.inter (((((flightBad_meas hT s).inter hU).preimage
    (continuous_flow0 _).measurable).inter (closeFlight_meas _ _)).preimage measurable_exitAt
    |>.inter (measurableSet_lt measurable_tanH.norm measurable_const))

theorem tested_mass (i : Fin T.k) (b : Label T) (s : ℝ)
    {U : Set X} (hT : T.FiniteHorizon) (hU : MeasurableSet U) :
    T.outO (i,0) ((flow0 (offset T) ⁻¹' (flightBad T s ∩ U) ∩ closeFlight b s) ∩
      {y | |tanH (T.ctr b.1 b.2) (T.radius b.1) y| < s}) =
      lineMeasure (testedLines T i b s U) := by
  have hm := (((flightBad_meas hT s).inter hU).preimage
      (continuous_flow0 (offset T)).measurable).inter (closeFlight_meas b s)
  have hl : MeasurableSet {y | |tanH (T.ctr b.1 b.2) (T.radius b.1) y| < s} :=
    measurableSet_lt measurable_tanH.norm measurable_const
  rw [← lintegral_indicator_one (hm.inter hl),← lintegral_indicator_one (testedLines_meas hT i b s hU)]
  unfold outO
  rw [lintegral_exitAt (T.radius_pos i) (measurable_one.indicator (hm.inter hl))]
  apply lintegral_congr_ae
  filter_upwards [ae_lineMeasure] with y hy
  have he : tanH (T.ctr b.1 b.2) (T.radius b.1) (exitAt (T.ctr i 0) (T.radius i) y) =
      tanH (T.ctr b.1 b.2) (T.radius b.1) y := tanH_line hy _
  by_cases hm' : y ∈ meets (T.ctr i 0) (T.radius i)
  · rw [indicator_of_mem hm']
    have eq : exitAt (T.ctr i 0) (T.radius i) y ∈
        ((flow0 (offset T) ⁻¹' (flightBad T s ∩ U) ∩ closeFlight b s) ∩
          {y | |tanH (T.ctr b.1 b.2) (T.radius b.1) y| < s}) ↔ y ∈ testedLines T i b s U := by
      simp only [testedLines,mem_inter_iff,mem_preimage,mem_ofPred_eq,he,hm',true_and]
    by_cases h : y ∈ testedLines T i b s U
    · rw [indicator_of_mem (eq.mpr h),indicator_of_mem h]; rfl
    rw [indicator_of_notMem (mt eq.mp h),indicator_of_notMem h]
  rw [indicator_of_notMem hm',indicator_of_notMem (show y ∉ testedLines T i b s U from
    fun h => hm' h.1)]

theorem restricted_flux (hT : T.FiniteHorizon) :
    ∃ F : Fin T.k → Finset (Label T), ∀ s : ℝ, s ≤ min 1 ((offset T)^2) →
    ∀ U : Set X, MeasurableSet U →
    T.muFlat (offset T) (flightBad T s ∩ U) ≤
      (T.cellMeasure univ)⁻¹ * ∑' i : Fin T.k, ∑ b ∈ F i, lineMeasure (testedLines T i b s U) := by
  classical
  obtain ⟨c,hc,hf⟩ := Motion.constants hT (offset_pos hT) (offset_separation hT)
  let F (i : Fin T.k) := (T.finite_near (T.ctr i 0)
    (fun _ => T.radius i + c.τmax + c.κ⁻¹ + 1)).toFinset
  refine ⟨F,fun s hs U hU => ?_⟩
  have hm := (flightBad_meas hT s).inter hU
  have hm' := hm.preimage (continuous_flow0 (offset T)).measurable
  rw [muFlat_apply (offset_separation hT) (offset_lt hT) hm,← lintegral_indicator_one hm',lintegral_mu]
  refine mul_le_mul_right (tsum_le_tsum fun i => ?_) _
  rw [lintegral_indicator_one hm']
  let A (b : Label T) := (flow0 (offset T) ⁻¹' (flightBad T s ∩ U) ∩ closeFlight b s) ∩
    {y | |tanH (T.ctr b.1 b.2) (T.radius b.1) y| < s}
  refine (measure_mono_ae (t := ⋃ b ∈ F i, A b) ?_).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b _ =>
      (tested_mass i b s hT hU).le))
  filter_upwards [ae_outO (T := T) (i,0)] with x hx hx'
  obtain ⟨w,he,hw⟩ := hx'.1
  rw [w.shifted hT] at he
  have he' := congrArg (flow0 (-(offset T))) he
  rw [flow0_flow0,flow0_flow0,add_neg_cancel,flow0_zero',flow0_zero'] at he'
  subst x
  obtain ⟨b,hb,ht⟩ := slab_of_failure hT w 0 (hs.trans (min_le_right _ _)) hw
  refine mem_iUnion₂.mpr ⟨b,?_,⟨hx',(closeFlight_iff w 0).mpr ht⟩,hb⟩
  obtain ⟨t,ht,hd⟩ := ht
  unfold F
  rw [Set.Finite.mem_toFinset]
  change ‖T.ctr i 0 - T.ctr b.1 b.2‖ ≤ T.radius i + c.τmax + c.κ⁻¹ + 1
  have h0 : ‖T.ctr i 0 - w.q 0‖ = T.radius i := (norm_sub_rev _ _).trans hx.2
  have h1 : ‖w.q 0 - (w.q 0 + t • w.v 0)‖ ≤ c.τmax := by
    rw [sub_add_cancel_left,norm_neg,norm_smul,w.v_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans (Cutoff.length_bounds w 0 hc hf).2
  have h2 : ‖w.q 0 + t • w.v 0 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + 1 := by
    nlinarith only [hd,hs.trans (min_le_left _ _),T.radius_pos b.1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w.q 0) _).trans
    ((add_le_add h0.le ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h1 h2))).trans ?_)
  linarith only [hc.radius_le b.1]

end Flows.Billiards3D.Section.Polygon
end
