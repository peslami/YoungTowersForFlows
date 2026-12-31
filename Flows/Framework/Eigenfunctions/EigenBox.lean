module

public import Flows.Framework.Eigenfunctions.EigenCorners
public import Flows.Framework.Cancellation.OffsetMass

/-! # Selection of four corners for a fixed frequency -/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
open Boxes
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {b : ℝ} {W : X → ℂ} {U : (ℕ → ι) → ℂ}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {C c γ D β α r : ℝ}
    {G : Boxes.Data X Y} {w : X → ℝ≥0∞}

/-- A box meeting the distinguished set.
If every such intersection had zero mass, the entire
distinguished set up to a null set would be uncovered. -/
theorem eigen_box (hg : Geometry T.ν V.stableMeasure Z weights C α r G)
    (hw : w ∈ weights) (hl : ∀ x, 1 ≤ w x) (hr : ENNReal.ofReal (C*r^α) < T.ν Z) :
    ∃ P : G.boxes, 0 < T.ν (Z ∩ P.val.1) := by
  let _ := hg.countable.to_subtype
  let _ : IsFiniteMeasure V.stableMeasure :=
    ⟨V.stable_mass.trans_lt ENNReal.one_lt_top⟩
  by_contra! hn
  let N := ⋃ P : G.boxes, Z ∩ P.val.1
  have hN : T.ν N = 0 := measure_iUnion_null fun P => nonpos_iff_eq_zero.mp (hn P)
  have hs : (Z \ N) ×ˢ (univ : Set Y) ⊆ (Z ×ˢ univ) \ G.covered := by
    intro p hp
    refine ⟨⟨hp.1.1,hp.2⟩,?_⟩
    intro he
    obtain ⟨P,hP,hq⟩ := mem_iUnion₂.mp he
    exact hp.1.2 (mem_iUnion.mpr ⟨⟨P,hP⟩,hp.1.1,hq.1⟩)
  have hle : T.ν ≤ T.ν.withDensity w :=
    le_trans withDensity_one.symm.le (withDensity_mono (Eventually.of_forall hl))
  have hu := (measure_mono hs).trans (hg.uncovered w hw)
  rw [Measure.prod_prod,V.stable_mass,mul_one] at hu
  apply hr.not_ge
  exact (measure_sdiff_null hN).symm.le.trans ((hle _).trans hu)

/-- Central scale.
Every dyadic outer scale lies in its own admissible band. -/
theorem eigen_central_scale (hβ : 0 < β) (hr : ∃ n : ℕ, r = (1/2:ℝ)^n) :
    r ∈ Icc (r^(1+β)) (r^(1-β)) := by
  obtain ⟨n,hn⟩ := hr
  have hp : 0 < r := by rw [hn]; positivity
  have hu : r ≤ 1 := by rw [hn]; exact pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hu
      (show (1:ℝ) ≤ 1 + β by linarith)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hu
    (show 1 - β ≤ (1:ℝ) by linarith)

/-- Scale for a given frequency.
Choose the scale so that the uncovered mass is small and the
upper displacement estimate excludes a full period. -/
theorem eigen_scale {δ : ℝ} {m : ℝ≥0∞} (hm : 0 < m) (hm' : m ≠ ∞)
    (hδ : 0 < δ) (hα : 0 < α) (C b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ (∃ n : ℕ, r = (1/2:ℝ)^n) ∧
      ENNReal.ofReal (C*r^α) < m ∧ |b| * (C*(C*r)) < 2 * Real.pi := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hu : Tendsto (fun n : ℕ => C * ((1/2:ℝ)^n)^α) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ht.rpow_const_nhds_zero hα).const_mul C
  have hb : Tendsto (fun n : ℕ => |b| * (C*(C*(1/2:ℝ)^n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((ht.const_mul C).const_mul C).const_mul |b|
  have hp := ENNReal.toReal_pos hm.ne' hm'
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ht.eventually_lt_const hδ).and
    ((hu.eventually_lt_const hp).and
      (hb.eventually_lt_const (by positivity : 0 < 2 * Real.pi)))).exists
  exact ⟨(1/2:ℝ)^n,by positivity,h₁,⟨n,rfl⟩,
    ((ENNReal.ofReal_lt_ofReal_iff hp).mpr h₂).trans_eq (ENNReal.ofReal_toReal hm'),h₃⟩

variable {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ D β r r (σ P))

/-- Positive mass of large displacements.
Use the constant test one in the lower bound of one box.
The two normalized past measures contribute one section mass. -/
theorem eigen_large_offsets [IsFiniteMeasure (T.ν.withDensity w)]
    (hl : ∀ x, 1 ≤ w x) (hc : 0 < c) (P : G.boxes) (hp : 0 < T.ν (Z ∩ P.val.1)) :
    0 < V.witnessSquare hg hZ h w (V.largeOffsets c r) := by
  let _ := hg.countable.to_subtype
  let _ : IsFiniteMeasure V.E.m.snd := ⟨V.E.mass.trans_lt ENNReal.one_lt_top⟩
  have hle : T.ν ≤ T.ν.withDensity w :=
    le_trans withDensity_one.symm.le (withDensity_mono (Eventually.of_forall hl))
  have hj := (hg.positive P.val P.property).2
  rw [stableMeasure,Measure.map_apply V.measurable (hg.measurable P.val P.property).2] at hj
  have hb := V.box_lower hg hZ h (w := w) P
    (measurable_const (a := (1:ℝ≥0∞))) (fun _ _ _ _ _ _ => rfl)
  dsimp only at hb
  rw [setLIntegral_const,one_mul,Measure.prod_prod,setLIntegral_const,one_mul] at hb
  rw [witnessSquare,Measure.sum_apply_of_countable]
  have hp' := hp.trans_le (hle _)
  refine lt_of_lt_of_le ?_ (hb.trans (le_tsum (fun R : G.boxes =>
    (((h R).estimates.joint (hZ.inter (hg.measurable R.val R.property).1) w).prod
      (sectionSquare V.E.m.snd (V.π ⁻¹' R.val.2))) (V.largeOffsets c r)) P))
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
    (mul_ne_zero hp'.ne' hj.ne'))

/-- Both futures for either past.
The first endpoint bound at threshold one and the second
endpoint bound transfer a full set to the two futures in each
triple. Either past projection leaves the same witness measure. -/
theorem eigen_endpoints [IsFiniteMeasure (T.ν.withDensity w)]
    (hw : Measurable w) (hw' : w ∈ weights) {Q : X × (ℕ → ι) → Prop}
    (hq : ∀ᵐ p ∂T.ν.prod V.E.m.snd, Q p) (j : Bool) :
    ∀ᵐ z ∂V.witnessSquare hg hZ h w,
      Q (z.1.2.1,(witnessSide j z).2) ∧ Q (z.1.2.2.1,(witnessSide j z).2) := by
  have hp : ∀ᵐ p ∂(T.ν.withDensity w).prod V.E.m.snd, Q p := by
    rw [V.weighted_product hw]
    exact (withDensity_absolutelyContinuous _ _).ae_le hq
  have ht : ∀ᵐ p ∂V.witnessMeasure hg hZ h w, Q (p.1.2.1,p.2) ∧ Q (p.1.2.2.1,p.2) := by
    have hu := ae_mono (V.witness_middle hg hZ h hw hw')
      (Measure.smul_absolutelyContinuous.ae_le hp)
    have hv := ae_mono (V.witness_second hg hZ h hw hw')
      (Measure.smul_absolutelyContinuous.ae_le hp)
    exact (ae_of_ae_map ((measurable_fst.comp measurable_snd).prodMap
      measurable_id).aemeasurable hu).and (ae_of_ae_map
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMap
          measurable_id).aemeasurable hv)
  rw [← V.witnessSquare_map hg hZ h w j] at ht
  have hk := ae_of_ae_map (measurable_witnessSide j).aemeasurable ht
  exact hk

include hg hZ h in
/-- Four admissible corners.
Intersect the full sets at the two pasts with the positive
measure set of displacements of the prescribed size. -/
theorem eigen_admissible [IsFiniteMeasure (T.ν.withDensity w)]
    (hw : Measurable w) (hw' : w ∈ weights) (hl : ∀ x, 1 ≤ w x)
    (hC : 0 < C) (hc : 0 < c) (hr : 0 < r)
    (hp : ENNReal.ofReal (C*r^α) < T.ν Z)
    {Q : X × (ℕ → ι) → Prop} (hq : ∀ᵐ p ∂T.ν.prod V.E.m.snd, Q p) :
    ∃ x z y v, Q (x,y) ∧ Q (z,y) ∧ Q (x,v) ∧ Q (z,v) ∧
      c*r ≤ |displacement T.B.shift x z (V.π y) (V.π v)| ∧
      |displacement T.B.shift x z (V.π y) (V.π v)| ≤ C*(C*r) := by
  obtain ⟨P,hP⟩ := V.eigen_box hg hw' hl hp
  have h₁ := V.eigen_endpoints hg hZ h hw hw' hq false
  have h₂ := V.eigen_endpoints hg hZ h hw hw' hq true
  have hu := V.witnessOffset_le (w := w) hg hZ h hC.le hr.le
  obtain ⟨q,hq',hy,hv,hu'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (V.eigen_large_offsets hg hZ h hl hc P hP).ne' (ae_restrict_of_ae (h₁.and (h₂.and hu)))
  exact ⟨q.1.2.1,q.1.2.2.1,q.2.1,q.2.2,hy.1,hy.2,hv.1,hv.2,hq',hu'⟩

/-- For Lemma 7.2. Exclusion of a nonvanishing coefficient.
Fix one visit weight and then a small dyadic scale for the
frequency. The four identities force a short nonzero period. -/
theorem eigen_nonvanishing_false (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (hb : b ≠ 0) (hx : ∀ᵐ x ∂T.ν, W x ≠ 0)
    (he : ∀ᵐ p ∂T.ν.prod V.E.m.snd, V.correctedEigen b W p = U p.2) : False := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m.snd := ⟨V.E.mass.trans_lt ENNReal.one_lt_top⟩
  let ε : Ioc (0:ℝ) H.δ := ⟨H.δ,H.range_pos,le_rfl⟩
  let w := fun x => ENNReal.ofReal (H.w ε x)
  have hw : w ∈ H.densities := ⟨ε,rfl⟩
  obtain ⟨hm,hl,hi⟩ := H.density hw
  let _ : IsFiniteMeasure (T.ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hi.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨δ,hδ,hd⟩ := hD.bands
  obtain ⟨r,hr,hr',hdy,hp,hu⟩ := eigen_scale hD.positive (measure_ne_top _ _)
    hδ hD.decay C b
  obtain ⟨G,hG⟩ := hd r hr hr' hdy
  choose σ hs using fun P : G.boxes =>
    hG.triples r hdy (eigen_central_scale hD.width.1 hdy) P.val P.property
  have hq := he.and (Measure.quasiMeasurePreserving_fst.ae hx)
  obtain ⟨x,z,y,v,hxy,hzy,hxv,hzv,h₁,h₂⟩ := V.eigen_admissible hG.geometry hD.measurable
    hs hm hw hl hD.upper hD.lower hr hp hq
  exact V.eigen_corners_false hb hxy.2 hxy.1 hzy.1 hxv.1 hzv.1
    ((mul_pos hD.lower hr).trans_le h₁)
    ((mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)).trans_lt hu)

end
end Flows.Framework.YoungStructure.Realization
