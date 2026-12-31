import Flows.Billiards3D.Endpoints.Slice

/-! # The list of possible next balls at a fixed starting point -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table}

section
variable (d : Control T)

/-- One flight recorded relative to the initial translate.
The initial obstacle label need only be recorded once. -/
def options : Set (Fin T.k × (Fin 3 → ℤ)) :=
  ⋃ i : Fin T.k, {a | ‖T.ctr i 0 - T.ctr a.1 a.2‖ ≤ T.radius i + d.L + T.radius a.1}

/-- Options finite. -/
theorem options_finite : (options d).Finite :=
  Set.finite_iUnion fun i => T.finite_near (T.ctr i 0) (fun j => T.radius i + d.L + T.radius j)

instance : Fintype (options d) := (options_finite d).fintype

variable (w : Orbit T) (i : ℤ)

/-- Step ball. -/
def stepBall := ((w.ball (i+1)).1,(w.ball (i+1)).2 - (w.ball i).2)

/-- A flight gives one of the finite choices. -/
theorem stepBall_mem : stepBall w i ∈ options d := by
  refine mem_iUnion.mpr ⟨(w.ball i).1,?_⟩
  have he : T.ctr (w.ball i).1 0 - T.ctr (stepBall w i).1 (stepBall w i).2 =
      -(w.radial i) - w.length i • w.v i + w.radial (i+1) := by
    simp only [Orbit.radial,w.flight i,stepBall,Table.ctr,lattice_zero,lattice_sub]
    abel
  change ‖_ - _‖ ≤ w.radius i + d.L + w.radius (i+1)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [w.radial_norm]
  refine add_le_add (le_trans (norm_sub_le _ _) ?_) le_rfl
  rw [norm_neg,w.radial_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (w.length_pos _),
    w.v_unit,mul_one]
  exact add_le_add le_rfl (d.upper _ _)

/-- Itinerary. -/
def itinerary (n : ℕ) (j : Fin n) : options d := ⟨_,stepBall_mem d w (i+j)⟩

/-- Itinerary card. -/
theorem itinerary_card (n : ℕ) :
    Fintype.card (Fin n → options d) = Fintype.card (options d) ^ n := by
  rw [Fintype.card_fun,Fintype.card_fin]

variable {w i d} {u : Orbit T} {n : ℕ}

/-- Each itinerary prescribes every lifted ball.
The initial positions are equal. -/
theorem itinerary_eq (hq : w.q i = u.q i)
    (he : itinerary d w i n = itinerary d u i n) :
    ∀ j ∈ Icc i (i+n), w.ball j = u.ball j := by
  have h₀ : w.ball i = u.ball i := by
    have hs := w.sphere i
    change ‖w.q i - _‖ = _ at hs
    rw [hq] at hs
    exact Table.obstacle_unique hs (u.sphere _)
  have h (k : ℕ) (hk : k ≤ n) : w.ball (i+k) = u.ball (i+k) := by
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      have hs := congrArg Subtype.val (congrFun he ⟨k,hk⟩)
      change stepBall w (i+k) = stepBall u (i+k) at hs
      rw [Nat.cast_succ,← add_assoc]
      unfold stepBall at hs
      rw [ih (by omega)] at hs
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hs
      exact Prod.ext h₁ (sub_left_inj.mp h₂)
  rintro j ⟨hj,hj'⟩
  convert h (j-i).toNat (by omega) using 2 <;> omega

end

section
variable {z w : Orbit T} {n : ℕ} {d : Control T}

/-- The initial states and their direction sets.
The lift of a regular orbit has no tangencies on either side. -/
def realized (T : Table) := {x | ∃ w : Orbit T, w.col 0 = x}
/-- Directions. -/
def directions (T : Table) (q : E3) := {v | (q,v) ∈ realized T}
/-- Piece. -/
def piece (q : E3) (b : Fin (n+1) → options d) :=
  {v | ∃ w : Orbit T, w.q 0 = q ∧ w.v 0 = v ∧ itinerary d w 0 (n+1) = b}

/-- Itinerary eq. -/
theorem Follows.itinerary_eq (h : Follows z 0 n w) (d : Control T) :
    itinerary d z 0 (n+1) = itinerary d w 0 (n+1) := by
  funext j
  apply Subtype.ext
  change stepBall z (0+j.val) = stepBall w (0+j.val)
  rw [stepBall,stepBall,h.same _ ⟨by omega,by omega⟩,h.same (0+j.val) ⟨by omega,by omega⟩]

/-- Piece eq. -/
theorem piece_eq (z : Orbit T) (d : Control T) (n : ℕ) :
    piece (z.q 0) (itinerary d z 0 (n+1)) = slice z 0 n := by
  ext v
  constructor
  · rintro ⟨w,hq,rfl,he⟩
    refine ⟨w,⟨hq.symm,?_⟩,rfl⟩
    rw [add_assoc,← Nat.cast_one (R := ℤ),← Nat.cast_add]
    exact itinerary_eq hq.symm he.symm
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,hw.start.symm,rfl,(hw.itinerary_eq d).symm⟩

/-- Pieces. -/
theorem pieces (q : E3) (d : Control T) (n : ℕ) :
    directions T q = ⋃ b : Fin (n+1) → options d, piece q b := by
  ext v
  rw [mem_iUnion]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,w,congrArg Prod.fst hw,congrArg Prod.snd hw,rfl⟩
  rintro ⟨_,w,hq,hv,_⟩
  exact ⟨w,Prod.ext hq hv⟩

/-- Slice eq. -/
theorem slice_eq (z : Orbit T) (n : ℕ) :
    slice z 0 n = directions T (z.q 0) ∩
      ⋂ j : Fin (n+2), {v | T.F^[j.val] (z.q 0,v) ∈ T.onO (z.ball j.val)} := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨w,Prod.ext hw.start.symm rfl⟩,mem_iInter.mpr fun j => ?_⟩
    rw [mem_ofPred,hw.start,show (w.q 0,w.v 0) = w.col 0 from rfl,w.iterate,zero_add,
      hw.same _ ⟨by omega,by omega⟩]
    exact w.sphere _
  rintro ⟨⟨w,hw⟩,h⟩
  refine ⟨w,⟨(congrArg Prod.fst hw).symm,?_⟩,congrArg Prod.snd hw⟩
  rintro j ⟨hj,hk⟩
  have h₁ := mem_iInter.mp h (⟨j.toNat,by omega⟩ : Fin (n+2))
  simp only [mem_ofPred,← hw,w.iterate,zero_add,Int.toNat_of_nonneg hj] at h₁
  exact Table.onO_unique h₁ (w.sphere _)

/-- Borel criterion for a realized itinerary. -/
theorem slice_measurable (hm : MeasurableSet (realized T)) (z : Orbit T) (n : ℕ) :
    MeasurableSet (slice z 0 n) := by
  rw [slice_eq]
  have hq : Measurable (fun v : E3 => (z.q 0,v)) := measurable_const.prodMk measurable_id
  exact (hq hm).inter (MeasurableSet.iInter fun j =>
    ((Table.measurable_F.iterate j.val).comp hq) (Table.measurableSet_onO _))

end

section
variable {z w : Orbit T} {n : ℕ} {d : Control T}

/-- An ambient representative of the future product.
The indices start at one. -/
def forwardProduct (T : Table) (n : ℕ) (x : E3 × E3) :=
  ∏ j ∈ Finset.range n, ⟪(T.F^[j+1] x).2,T.nrm (T.F^[j+1] x).1⟫⁻¹

/-- Forward product measurable. -/
theorem forwardProduct_measurable (T : Table) (n : ℕ) :
    Measurable (forwardProduct T n) := by
  unfold forwardProduct
  refine Finset.measurable_prod _ fun j _ => ?_
  have h := (Table.measurable_F (T := T)).iterate (j+1)
  exact (h.snd.inner (Table.measurable_nrm.comp h.fst)).inv

/-- Forward product eq. -/
theorem forwardProduct_eq (z : Orbit T) (i : ℤ) (n : ℕ) :
    forwardProduct T n (z.col i) = ∏ j ∈ Finset.range n, (z.cosine (i+j+1))⁻¹ := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [z.iterate,Nat.cast_succ,← add_assoc,Table.nrm_eq (z.sphere _)]
  rfl

/-- Forward product pos. -/
theorem forwardProduct_pos (z : Orbit T) (i : ℤ) (n : ℕ) :
    0 < forwardProduct T n (z.col i) := by
  rw [forwardProduct_eq]
  exact Finset.prod_pos fun j _ => inv_pos.mpr (z.cosine_pos _)

/-- Total area of one copy of the obstacles. -/
def totalArea (T : Table) :=
  ∑ j, sphereArea (T.ctr j 0) (T.radius j) univ

/-- Total area lt top. -/
theorem totalArea_lt_top (T : Table) : totalArea T < ∞ :=
  ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _

/-- Wall mass. -/
theorem wall_mass (c : E3) (r : ℝ) :
    sphereArea c r univ = ENNReal.ofReal (r^2) * Billiard3D.area univ := by
  simpa using lintegral_sphereArea (c := c) (r := r) (g := fun _ => 1) measurable_const

/-- Wall le total area. -/
theorem wall_le_totalArea (c : E3) (j : Fin T.k) :
    sphereArea c (T.radius j) univ ≤ totalArea T := by
  have he : sphereArea c (T.radius j) univ =
      sphereArea (T.ctr j 0) (T.radius j) univ := by rw [wall_mass,wall_mass]
  rw [he,totalArea]
  exact Finset.single_le_sum (f := fun k => sphereArea (T.ctr k 0) (T.radius k) univ)
    (fun _ _ => bot_le) (Finset.mem_univ j)

/-- Piece bound. -/
theorem piece_bound (hm : MeasurableSet (realized T)) (q : E3)
    (b : Fin (n+1) → options d) :
    (∫⁻ v in piece q b, ENNReal.ofReal (gain d ^ (n+1) * forwardProduct T (n+1) (q,v))
      ∂Billiard3D.area) ≤ totalArea T := by
  rcases (piece q b).eq_empty_or_nonempty with he|⟨_,w,rfl,rfl,rfl⟩
  · simp [he]
  rw [piece_eq]
  refine (slice_bound (slice_measurable hm w n) (Subset.refl _) d
    (P := fun v => forwardProduct T (n+1) (w.q 0,v)) ?_).trans (wall_le_totalArea _ _)
  intro z hz _
  rw [hz.start,show (z.q 0,z.v 0) = z.col 0 from rfl,forwardProduct_eq]

/-- Endpoints, area integral over all realized directions. -/
theorem direction_bound (hm : MeasurableSet (realized T)) (d : Control T) (q : E3) (n : ℕ) :
    (∫⁻ v in directions T q, ENNReal.ofReal (gain d ^ (n+1) * forwardProduct T (n+1) (q,v))
      ∂Billiard3D.area) ≤
      (Fintype.card (options d) : ℝ≥0∞) ^ (n+1) * totalArea T := by
  rw [pieces q d n]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine le_trans (Finset.sum_le_sum fun b _ => piece_bound hm q b) ?_
  rw [Finset.sum_const,Finset.card_univ,itinerary_card,nsmul_eq_mul,Nat.cast_pow]

end

section
variable (d : Control T) (n : ℕ)

/-- The future product with the gain included. -/
def weightedProduct (x : E3 × E3) :=
  ENNReal.ofReal (gain d ^ n * forwardProduct T n x)

/-- Weighted product measurable. -/
theorem weightedProduct_measurable : Measurable (weightedProduct d n) :=
  (measurable_const.mul (forwardProduct_measurable _ _)).ennreal_ofReal

/-- Direction cost. -/
def directionCost := (Fintype.card (options d) : ℝ≥0∞) ^ n * totalArea T

/-- Weighted product direction. -/
theorem weightedProduct_direction (hm : MeasurableSet (realized T)) (q a : E3) (ha : ‖a‖ = 1) :
    (∫⁻ v, (realized T).indicator (weightedProduct d (n+1)) (q,v) * ENNReal.ofReal ⟪v,a⟫
      ∂Billiard3D.area) ≤ directionCost d (n+1) := by
  have hs : MeasurableSet (directions T q) :=
    (measurable_const.prodMk measurable_id) hm
  have h := direction_bound hm d q n
  rw [← lintegral_indicator hs] at h
  apply le_trans _ h
  refine lintegral_mono_ae (ae_area.mono fun v hv => ?_)
  by_cases hq : (q,v) ∈ realized T
  · rw [indicator_of_mem hq,indicator_of_mem (show v ∈ directions T q from hq)]
    have hh := abs_real_inner_le_norm v a
    rw [ha,hv,mul_one] at hh
    exact mul_le_of_le_one_right bot_le
      (ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans hh))
  rw [indicator_of_notMem hq,zero_mul]
  exact bot_le

/-- Weighted product obstacle. -/
theorem weightedProduct_obstacle (hm : MeasurableSet (realized T)) (i : Fin T.k) :
    (∫⁻ x, (realized T).indicator (weightedProduct d (n+1)) x ∂T.outO (i,0)) ≤
      sphereArea (T.ctr i 0) (T.radius i) univ * directionCost d (n+1) := by
  rw [Table.outO,lintegral_outMeasure' (T.radius_pos i)
    ((weightedProduct_measurable _ _).indicator hm),wall_mass,mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have he := lintegral_const (μ := Billiard3D.area) (directionCost d (n+1))
  rw [mul_comm] at he
  apply le_trans _ he.le
  exact lintegral_mono_ae (ae_area.mono fun a ha => weightedProduct_direction _ _ hm _ a ha)

/-- The product estimate for one time direction. -/
theorem weightedProduct_integral (hm : MeasurableSet (realized T))
    (hr : ∀ᵐ x ∂T.mu, x ∈ realized T) :
    (∫⁻ x, weightedProduct d (n+1) x ∂T.mu) ≤
      (T.cellMeasure univ)⁻¹ * (totalArea T * directionCost d (n+1)) := by
  have he : weightedProduct d (n+1) =ᵐ[T.mu] (realized T).indicator (weightedProduct d (n+1)) :=
    hr.mono fun _ h => (indicator_of_mem h _).symm
  rw [lintegral_congr_ae he,Table.lintegral_mu,tsum_fintype]
  refine mul_le_mul' le_rfl ?_
  conv_rhs => lhs; unfold totalArea
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => weightedProduct_obstacle d n hm i

end

end Flows.Billiards3D.Section.Curvature
