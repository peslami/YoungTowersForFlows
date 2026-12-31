import Flows.Billiards3D.Endpoints.Count

/-! # Endpoint coordinates with both initial position and direction variable -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {z w u : Orbit T} {n : ℕ}

/-- Lifted itineraries starting at the zeroth collision.
The terminal collision has index n+1. Both endpoints are included. -/
def SameChain (z : Orbit T) (n : ℕ) (w : Orbit T) :=
  ∀ j ∈ Icc (0:ℤ) (n+1), z.ball j = w.ball j

/-- Chain. -/
def chain (z : Orbit T) (n : ℕ) := {x | ∃ w, SameChain z n w ∧ w.col 0 = x}

/-- Endpoint map. -/
def endpointMap (z : Orbit T) (n : ℕ) (x : E3 × E3) := (x.1,(route z 0 (n+1) x).1)

/-- Refl. -/
theorem SameChain.refl (z : Orbit T) (n : ℕ) : SameChain z n z := fun _ _ => rfl

/-- Symm. -/
theorem SameChain.symm (h : SameChain z n w) : SameChain w n z :=
  fun j hj => (h j hj).symm

/-- Trans. -/
theorem SameChain.trans (h : SameChain z n w) (k : SameChain w n u) : SameChain z n u :=
  fun j hj => (h j hj).trans (k j hj)

/-- Follows. -/
theorem SameChain.follows (h : SameChain z n w) (hq : z.q 0 = w.q 0) :
    Follows z 0 n w :=
  ⟨hq,by simpa only [SameChain,zero_add] using h⟩

/-- Route eq. -/
theorem SameChain.route_eq (h : SameChain z n w) : route z 0 (n+1) = route w 0 (n+1) := by
  apply route_same
  rw [Nat.cast_succ,zero_add]
  exact fun _ hj => h _ ⟨hj.1.le,hj.2⟩

/-- Endpoint. -/
theorem SameChain.endpoint (h : SameChain z n w) :
    endpointMap z n (w.col 0) = (w.q 0,w.q (n+1)) := by
  rw [endpointMap,h.route_eq,route_col,Nat.cast_succ,zero_add]
  rfl

/-- Target. -/
theorem SameChain.target (h : SameChain z n w) (v : E3) :
    endpointMap z n (w.q 0,v) = (w.q 0,terminal w 0 n v) := by
  rw [endpointMap,h.route_eq]
  rfl

/-- Fiber. -/
theorem SameChain.fiber (h : SameChain z n w) (v : E3) :
    (w.q 0,v) ∈ chain z n ↔ v ∈ slice w 0 n := by
  constructor
  · rintro ⟨u,k,he⟩
    exact ⟨u,(h.symm.trans k).follows (congrArg Prod.fst he).symm,congrArg Prod.snd he⟩
  rintro ⟨u,k,rfl⟩
  have k' : SameChain w n u := by simpa only [SameChain,zero_add] using k.same
  exact ⟨u,h.trans k',Prod.ext k.start.symm rfl⟩

/-- Chain eq. -/
theorem chain_eq (z : Orbit T) (n : ℕ) :
    chain z n = realized T ∩
      ⋂ j : Fin (n+2), {x | T.F^[j.val] x ∈ T.onO (z.ball j.val)} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨w,rfl⟩,mem_iInter.mpr fun j => ?_⟩
    rw [mem_ofPred,w.iterate,zero_add,hw _ ⟨by omega,by omega⟩]
    exact w.sphere _
  rintro ⟨⟨w,rfl⟩,h⟩
  refine ⟨w,?_,rfl⟩
  rintro j ⟨hj,hk⟩
  have h₁ := mem_iInter.mp h (⟨j.toNat,by omega⟩ : Fin (n+2))
  simp only [mem_ofPred,w.iterate,zero_add,Int.toNat_of_nonneg hj] at h₁
  exact Table.onO_unique h₁ (w.sphere _)

/-- Chain measurable. -/
theorem chain_measurable (hm : MeasurableSet (realized T)) (z : Orbit T) (n : ℕ) :
    MeasurableSet (chain z n) := by
  rw [chain_eq]
  exact hm.inter (MeasurableSet.iInter fun j =>
    (Table.measurable_F.iterate j.val) (Table.measurableSet_onO _))

/-- The endpoint map is injective over the entire lifted itinerary. -/
theorem endpointMap_injective (z : Orbit T) (n : ℕ) : InjOn (endpointMap z n) (chain z n) := by
  rintro _ ⟨w,h,rfl⟩ _ ⟨u,k,rfl⟩ he
  rw [h.endpoint,k.endpoint] at he
  obtain ⟨hq,ht⟩ := Prod.mk.inj he
  have hf := (h.symm.trans k).follows hq
  have hw := (SameChain.refl w n).follows rfl
  refine Prod.ext hq (terminal_injective w 0 n ⟨w,hw,rfl⟩ ⟨u,hf,rfl⟩ ?_)
  change terminal w 0 n (w.v 0) = terminal w 0 n (u.v 0)
  rw [terminal_eq,congrFun hf.map_eq (u.v 0),terminal_eq,zero_add,ht]

/-- Endpoint map continuous. -/
theorem endpointMap_continuous (z : Orbit T) (n : ℕ) : ContinuousOn (endpointMap z n) (chain z n) := by
  rintro _ ⟨w,h,rfl⟩
  unfold endpointMap
  rw [h.route_eq]
  exact (continuousAt_fst.prodMk (route_diff w 0 (n+1)).continuousAt.fst).continuousWithinAt

/-- Endpoint map inverse. -/
theorem endpointMap_inverse (hm : MeasurableSet (realized T)) (z : Orbit T) (n : ℕ) :
    ∃ W : E3 × E3 → E3 × E3, Measurable W ∧ ∀ x ∈ chain z n, W (endpointMap z n x) = x := by
  have he := (endpointMap_continuous z n).measurableEmbedding (chain_measurable hm z n)
    (endpointMap_injective z n)
  obtain ⟨W,hW,h'⟩ := he.exists_measurable_extend
    (g := (Subtype.val : chain z n → E3 × E3)) measurable_subtype_coe (fun _ => inferInstance)
  exact ⟨W,hW,fun x hx => congrFun h' ⟨x,hx⟩⟩

/-- The direction determinant and density for a variable source.
The first position and the lifted itinerary determine the sphere pair. -/
def chainJac (z : Orbit T) (n : ℕ) (x : E3 × E3) :=
  area x.2 (wallNormal (center z (n+1)) (z.radius (n+1)) (endpointMap z n x).2)
    ((ContinuousLinearMap.fst ℝ E3 E3).comp
        ((fderiv ℝ (route z 0 (n+1)) x).comp (ContinuousLinearMap.inr ℝ E3 E3)))

/-- Pair density. -/
def pairDensity (z : Orbit T) (n : ℕ) (x : E3 × E3) :=
  ⟪x.2,wallNormal (center z 0) (z.radius 0) x.1⟫ / (chain z n).indicator (chainJac z n) x

/-- Initial. -/
theorem SameChain.initial (h : SameChain z n w) :
    wallNormal (center z 0) (z.radius 0) (w.q 0) = w.normal 0 := by
  rw [wallNormal,center,Orbit.radius,h _ ⟨le_rfl,by omega⟩]
  rfl

/-- Jac eq. -/
theorem SameChain.jac_eq (h : SameChain z n w) (v : E3) (hv : v ∈ slice w 0 n) :
    chainJac z n (w.q 0,v) = terminalJac w 0 n v := by
  obtain ⟨u,k,rfl⟩ := hv
  rw [chainJac,h.target,h.route_eq,center,Orbit.radius,h _ ⟨by omega,le_rfl⟩,
    terminalJac,zero_add,k.map_eq,k.start]
  have he : SameChain w n u := by simpa only [SameChain,zero_add] using k.same
  rw [he.route_eq,(terminal_diff u 0 n).fderiv]
  rfl

/-- Pair density. -/
theorem SameChain.pair_density (h : SameChain z n w) (v : E3) (hv : v ∈ slice w 0 n) :
    pairDensity z n (w.q 0,v) = ⟪v,w.normal 0⟫ / terminalJac w 0 n v := by
  unfold pairDensity
  rw [indicator_of_mem ((h.fiber v).mpr hv),h.jac_eq v hv,h.initial]

/-- Density. -/
theorem SameChain.density (h : SameChain z n w) :
    pairDensity z n (w.col 0) = w.cosine 0 * w.cosine (n+1) / jac w 0 n := by
  have k := (SameChain.refl w n).follows rfl
  change pairDensity z n (w.q 0,w.v 0) = _
  rw [h.pair_density _ ⟨w,k,rfl⟩,k.density,zero_add]

/-- Area state continuous. -/
theorem area_state_continuous {U : E3 × E3 → E3} {A : E3 × E3 → Op} {x : E3 × E3}
    (hu : ContinuousAt U x) (ha : ContinuousAt A x) :
    ContinuousAt (fun v => area v.2 (U v) (A v)) x := by
  have h (V : E3 × E3 → E3) (hv : ContinuousAt V x) :
      ContinuousAt (fun v => (innerSL ℝ v.2).smulRight (V v)) x := by
    exact (((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp
      ((innerSL ℝ (E := E3)).continuous.comp continuous_snd)).continuousAt).clm_apply hv
  have h' : ContinuousAt (fun v => expand v.2 (U v) (A v)) x :=
    (ha.mul (continuousAt_const.sub (h Prod.snd continuousAt_snd))).add (h U hu)
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp h').abs

/-- State jac. -/
def stateJac (A : E3 × E3 →L[ℝ] E3 × E3) : Op :=
   (ContinuousLinearMap.fst ℝ E3 E3).comp (A.comp (ContinuousLinearMap.inr ℝ E3 E3))

/-- Continuous state jac. -/
theorem continuous_stateJac : Continuous stateJac :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- State density continuous. -/
theorem stateDensity_continuous {x : E3 × E3} {c : E3} {r : ℝ}
    {L : E3 × E3 → E3 × E3} (hl : ContDiffAt ℝ 1 L x) :
    ContinuousAt (fun y => area y.2 (wallNormal c r (L y).1)
      (stateJac (fderiv ℝ L y))) x := by
  apply area_state_continuous
  · exact (continuousAt_const (y := r⁻¹)).smul (hl.continuousAt.fst.sub (continuousAt_const (y := c)))
  · exact continuous_stateJac.continuousAt.comp (hl.continuousAt_fderiv one_ne_zero)

/-- Chain jac continuous. -/
theorem chainJac_continuous (z : Orbit T) (n : ℕ) :
    ContinuousOn (chainJac z n) (chain z n) := by
  rintro _ ⟨w,h,rfl⟩
  have hd : ContDiffAt ℝ 1 (route z 0 (n+1)) (w.col 0) := by
    rw [h.route_eq]
    exact route_smooth _ _ _
  exact (stateDensity_continuous (c := center z (n+1)) (r := z.radius (n+1)) hd).continuousWithinAt

/-- Pair density measurable. -/
theorem pairDensity_measurable (hm : MeasurableSet (realized T)) (z : Orbit T) (n : ℕ) :
    Measurable (pairDensity z n) := by
  classical
  have h : Measurable ((chain z n).indicator (chainJac z n)) := by
    convert (chainJac_continuous z n).measurable_piecewise
      (g := fun _ => 0) continuousOn_const (chain_measurable hm z n) using 1
    ext1 x
    by_cases hx : x ∈ chain z n <;> simp [hx]
  have hm' : Measurable (fun x : E3 × E3 => wallNormal (center z 0) (z.radius 0) x.1) := by
    unfold wallNormal; fun_prop
  exact (measurable_snd.inner hm').div h

/-- The image of the endpoint coordinates. -/
def pairs (z : Orbit T) (n : ℕ) := endpointMap z n '' chain z n

/-- Pairs measurable. -/
theorem pairs_measurable (hm : MeasurableSet (realized T)) (z : Orbit T) (n : ℕ) :
    MeasurableSet (pairs z n) :=
  (chain_measurable hm z n).image_of_continuousOn_injOn (endpointMap_continuous z n)
    (endpointMap_injective z n)

/-- Image. -/
theorem SameChain.image (h : SameChain z n w) (q : E3) :
    (w.q 0,q) ∈ pairs z n ↔ q ∈ terminal w 0 n '' slice w 0 n := by
  constructor
  · rintro ⟨⟨a,v⟩,hv,he⟩
    have ha : a = w.q 0 := congrArg Prod.fst he
    subst a
    rw [h.target] at he
    exact ⟨v,(h.fiber v).mp hv,congrArg Prod.snd he⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,(h.fiber v).mpr hv,h.target v⟩

variable {F G : E3 × E3 → ℝ≥0∞}

/-- Fiber change. -/
theorem SameChain.fiber_change (h : SameChain z n w)
    (hm : MeasurableSet (realized T)) (hF : Measurable F) (hG : Measurable G)
    (he : ∀ x ∈ chain z n, G (endpointMap z n x) = ENNReal.ofReal (pairDensity z n x) * F x) :
    (∫⁻ v in slice w 0 n, ENNReal.ofReal ⟪v,w.normal 0⟫ * F (w.q 0,v) ∂Billiard3D.area) =
      ∫⁻ q in terminal w 0 n '' slice w 0 n, G (w.q 0,q)
        ∂sphereArea (center w (0+n+1)) (w.radius (0+n+1)) := by
  have hq : Measurable (fun v : E3 => (w.q 0,v)) := measurable_const.prodMk measurable_id
  refine slice_change (slice_measurable hm w n) (Subset.refl _)
    ((measurable_id.inner measurable_const).ennreal_ofReal.mul (hF.comp hq)) (hG.comp hq) ?_
  intro v hv
  have hh := he _ ((h.fiber v).mpr hv)
  rw [h.target,h.pair_density _ hv] at hh
  have hp := slice_pos (Subset.refl (slice w 0 n)) _ hv
  simp only [hh]
  rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

/-- Flux in each fiber of the first position. -/
theorem fiber_flux (hm : MeasurableSet (realized T)) (hF : Measurable F) (hG : Measurable G)
    (he : ∀ x ∈ chain z n, G (endpointMap z n x) = ENNReal.ofReal (pairDensity z n x) * F x)
    (a : E3) :
    (∫⁻ v, ENNReal.ofReal ⟪v,wallNormal (center z 0) (z.radius 0) a⟫ *
        (chain z n).indicator F (a,v) ∂Billiard3D.area) =
      ∫⁻ q, (pairs z n).indicator G (a,q) ∂sphereArea (center z (n+1)) (z.radius (n+1)) := by
  by_cases hx : ∃ v, (a,v) ∈ chain z n
  · obtain ⟨v,w,h,he'⟩ := hx
    have ha : w.q 0 = a := congrArg Prod.fst he'
    subst a
    have hl : (fun v => ENNReal.ofReal ⟪v,wallNormal (center z 0) (z.radius 0) (w.q 0)⟫ *
        (chain z n).indicator F (w.q 0,v)) =
        (slice w 0 n).indicator (fun v => ENNReal.ofReal ⟪v,w.normal 0⟫ * F (w.q 0,v)) := by
      funext v
      rw [h.initial]
      by_cases hv : v ∈ slice w 0 n
      · rw [indicator_of_mem hv,indicator_of_mem ((h.fiber v).mpr hv)]
      rw [indicator_of_notMem hv,indicator_of_notMem (mt (h.fiber v).mp hv),mul_zero]
    have hr : (fun q => (pairs z n).indicator G (w.q 0,q)) =
        (terminal w 0 n '' slice w 0 n).indicator (fun q => G (w.q 0,q)) := by
      funext q
      by_cases hq : q ∈ terminal w 0 n '' slice w 0 n
      · rw [indicator_of_mem hq,indicator_of_mem ((h.image q).mpr hq)]
      rw [indicator_of_notMem hq,indicator_of_notMem (mt (h.image q).mp hq)]
    have hs := slice_measurable hm w n
    have ht : ContinuousOn (terminal w 0 n) (slice w 0 n) :=
      fun v hv => (terminal_slice (Subset.refl _) v hv).continuousAt.continuousWithinAt
    have ht' := hs.image_of_continuousOn_injOn ht (terminal_injective w 0 n)
    rw [hl,hr,lintegral_indicator hs,lintegral_indicator ht',center,Orbit.radius,
      h _ ⟨by omega,le_rfl⟩]
    simpa only [zero_add,center,Orbit.radius] using h.fiber_change hm hF hG he
  have hq (q : E3) : (a,q) ∉ pairs z n := by
    rintro ⟨⟨b,v⟩,hv,hh⟩
    have hb : b = a := congrArg Prod.fst hh
    exact hx ⟨v,hb ▸ hv⟩
  simp only [indicator_of_notMem (fun h => hx ⟨_,h⟩),indicator_of_notMem (hq _),mul_zero,
    lintegral_zero]

/-- Ordinary area product on the two target spheres. -/
def pairArea (z : Orbit T) (n : ℕ) :=
  (sphereArea (center z 0) (z.radius 0)).prod
    (sphereArea (center z (n+1)) (z.radius (n+1)))

/-- Chain flux. -/
theorem chain_flux (hm : MeasurableSet (realized T)) {F G : E3 × E3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ x ∈ chain z n, G (endpointMap z n x) = ENNReal.ofReal (pairDensity z n x) * F x) :
    (∫⁻ x in chain z n, F x ∂T.outO (z.ball 0)) =
      ∫⁻ y in pairs z n, G y ∂pairArea z n := by
  have hs := chain_measurable hm z n
  have ht := pairs_measurable hm z n
  rw [← lintegral_indicator hs,← lintegral_indicator ht,Table.outO,outMeasure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_outDensity (hF.indicator hs),
    lintegral_prod _ (measurable_outDensity.mul (hF.indicator hs)).aemeasurable,
    pairArea,lintegral_prod _ (hG.indicator ht).aemeasurable]
  exact lintegral_congr (fiber_flux hm hF hG he)

/-- Flux density on one lifted itinerary.
The pointwise formula for pairDensity is SameChain.density. -/
theorem endpoint_flux (hm : MeasurableSet (realized T))
    {W : E3 × E3 → E3 × E3} (hW : Measurable W)
    (hi : ∀ x ∈ chain z n, W (endpointMap z n x) = x)
    {F : E3 × E3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in chain z n, F x ∂T.outO (z.ball 0)) =
      ∫⁻ y in pairs z n, ENNReal.ofReal (pairDensity z n (W y)) * F (W y) ∂pairArea z n := by
  refine chain_flux hm hF
    (((pairDensity_measurable hm z n).comp hW).ennreal_ofReal.mul (hF.comp hW)) ?_
  intro x hx
  simp only [hi x hx]

end Flows.Billiards3D.Section.Curvature
