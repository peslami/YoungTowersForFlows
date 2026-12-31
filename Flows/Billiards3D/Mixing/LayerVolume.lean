import Flows.Billiards3D.Flow.FlowVolume
import Flows.Billiards3D.Flow.BorelAction

/-! # Spherical layers in the periodic free cell -/

open Billiard3D Flows.Billiards3D.Volume MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Spheres

variable {T : Table} {q : E3} {r : ℝ}

/-- The half-open unit cube lies within distance three of zero. -/
theorem cell_bound (hq : q ∈ freeCell T) : ‖q‖ ≤ 3 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by norm_num,(Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans ?_⟩
  · rw [Real.norm_eq_abs,sq_abs]
    nlinarith [(hq.1 i).1,(hq.1 i).2]
  norm_num

/-- A shell around a single lifted obstacle. The factor
two allows selection of a point within twice the distance threshold. -/
def shell (x : E3) (R r : ℝ) := closedBall x (R+2*r) \ closedBall x R

/-- Coefficient of the shell volume bound. -/
def cost (R : ℝ) := (6*R^2 + 36*R + 72) * volume.real (ball (0:E3) 1)

/-- The difference of the two cubic volume formulas is linear
in the layer width up to a bounded factor for widths at most three. -/
theorem shell_volume (x : E3) {R : ℝ} (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ 3) :
    volume.real (shell x R r) ≤ cost R * r := by
  rw [shell,measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
    measure_closedBall_lt_top.ne,Measure.addHaar_real_closedBall _ _ (by positivity),
    Measure.addHaar_real_closedBall _ _ hR.le,finrank_euclideanSpace_fin,cost,← sub_mul,
    mul_right_comm _ _ r]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_left hr' (show 0 ≤ R*r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show r^2 ≤ 9 by nlinarith) hr.le
  linarith

/-- Finite horizon guarantees at least one obstacle. -/
theorem nonempty (h : T.FiniteHorizon) : T.scatterers.Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0 : E3)
  obtain ⟨t,ht⟩ := h 0 v hv
  exact ⟨_,interior_subset ht⟩

/-- One finite list of lifted centers covers the layers
for all widths under consideration. -/
def centers (T : Table) :=
  (T.finite_near 0 (fun i => T.radius i + 9)).toFinset

/-- Layers at the selected centers. -/
def shells (T : Table) (r : ℝ) (a : Fin T.k × (Fin 3 → ℤ)) :=
  shell (T.ctr a.1 a.2) (T.radius a.1) r

/-- Cover the near-boundary positions in the free cell. -/
theorem cover (h : T.FiniteHorizon) (hr : 0 < r) (hr' : r ≤ 3) :
    {q | infDist q T.scatterers ≤ r} ∩ freeCell T ⊆
      ⋃ a ∈ centers T, shells T r a := by
  rintro q ⟨hq,hcell⟩
  obtain ⟨y,hy,hqy⟩ := (infDist_lt_iff (x := q) (r := 2*r) (nonempty h)).mp
    (lt_of_le_of_lt hq (by linarith))
  obtain ⟨i,hy⟩ := mem_iUnion.mp hy
  obtain ⟨z,hz⟩ := mem_iUnion.mp hy
  have hd : dist y (T.ctr i z) ≤ T.radius i := hz
  have hd' : dist q (T.ctr i z) ≤ T.radius i + 2*r := by
    linarith [dist_triangle q y (T.ctr i z)]
  refine mem_iUnion.mpr ⟨(i,z),mem_iUnion.mpr ⟨?_,hd',?_⟩⟩
  · rw [centers, Set.Finite.mem_toFinset]
    change ‖(0:E3) - T.ctr i z‖ ≤ T.radius i + 9
    rw [← dist_eq_norm]
    have ht := dist_triangle (0:E3) q (T.ctr i z)
    rw [dist_zero_left q] at ht
    linarith [cell_bound hcell]
  · intro hqz
    exact hcell.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,hqz⟩⟩)

/-- Sum the shell estimates without counting overlaps negatively. -/
theorem cell_layer (h : T.FiniteHorizon) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → r ≤ 3 →
      volume.real ({q | infDist q T.scatterers ≤ r} ∩ freeCell T) ≤ K*r := by
  let K := ∑ a ∈ centers T, cost (T.radius a.1)
  have hK : 0 ≤ K := by
    refine Finset.sum_nonneg (fun a _ => ?_)
    have := T.radius_pos a.1
    unfold cost
    exact mul_nonneg (by positivity) measureReal_nonneg
  refine ⟨K+1,by positivity,fun r hr hr' => ?_⟩
  have hfin : volume (⋃ a ∈ centers T, shells T r a) ≠ ⊤ := by
    refine ((measure_biUnion_finset_le (centers T) (shells T r)).trans_lt
      (ENNReal.sum_lt_top.mpr ?_)).ne
    intro a _
    exact (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  refine (measureReal_mono (cover h hr hr') hfin).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)
  unfold K
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => shell_volume _ (T.radius_pos _) hr hr'

/-- The separately normalized area has mass at most one. -/
theorem area_bound : ((area univ)⁻¹ • area) univ ≤ 1 := by
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- Spherical layers have a uniform linear volume bound
under the normalized flow measure of the lifted model. -/
theorem flow_layer (h : T.FiniteHorizon) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ 3 →
      (flowVolume T).real {x | infDist x.1 T.scatterers ≤ r} ≤ B*r := by
  have : IsFiniteMeasure ((area univ)⁻¹ • area) :=
    ⟨area_bound.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨K,hK,hcell⟩ := cell_layer h
  let m := (volume : Measure E3).restrict (freeCell T)
  let c := (m univ)⁻¹.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨c*K+1,by positivity,?_⟩
  intro r hr hr'
  let S := {q | infDist q T.scatterers ≤ r}
  have hm : MeasurableSet S :=
    measurableSet_le (continuous_infDist_pt T.scatterers).measurable measurable_const
  have he : {x : E3 × E3 | infDist x.1 T.scatterers ≤ r} = S ×ˢ univ := by
    ext x
    simp [S]
  rw [he,flowVolume,measureReal_prod_prod]
  refine (mul_le_of_le_one_right measureReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using area_bound))).trans ?_
  change (((m univ)⁻¹ • m) S).toReal ≤ _
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [show m S = volume (S ∩ freeCell T) from Measure.restrict_apply hm]
  exact hcell r hr hr'

/-- Transfer the bound under a measurable projection.
The distance identity is needed only on a set of full flow volume. -/
theorem projected_layer (h : T.FiniteHorizon) {M : Type} [MeasurableSpace M]
    {π : E3 × E3 → M} (hπ : Measurable π) {d : M → ℝ} (hd : Measurable d)
    (he : ∀ᵐ x ∂flowVolume T, d (π x) = infDist x.1 T.scatterers) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ 3 →
      ((flowVolume T).map π).real {x | d x ≤ r} ≤ B*r := by
  obtain ⟨B,hB,hl⟩ := flow_layer h
  refine ⟨B,hB,fun r hr hr' => ?_⟩
  have he' : π ⁻¹' {x | d x ≤ r} =ᵐ[flowVolume T] {x | infDist x.1 T.scatterers ≤ r} := by
    filter_upwards [he] with x hx
    exact (show d (π x) ≤ r ↔ infDist x.1 T.scatterers ≤ r by rw [hx])
  rw [Measure.real,Measure.map_apply hπ (measurableSet_le hd measurable_const),measure_congr he']
  exact hl r hr hr'

end Flows.Billiards3D.Spheres

open Billiard3D Flows.Billiards3D.Volume MeasureTheory Set Metric
noncomputable section
namespace Flows.Billiards3D.FlightLayer

variable {T : Table} {x : E3 × E3} {t : ℝ}

/-- Euclidean distance during one straight flight. -/
theorem straight (hx : ‖x.2‖ = 1) (ht : 0 ≤ t) : dist x.1 (x.1 + t • x.2) = t := by
  rw [add_comm,dist_add_self_right,norm_smul,hx,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]

/-- Each impact costs only the elapsed flight time in position.
Restart from the outgoing velocity and estimate the remaining time. -/
theorem position_steps (n : ℕ) (hx : ‖x.2‖ = 1) (ht : 0 ≤ t) :
    dist x.1 (T.flowN n t x).1 ≤ t := by
  induction n generalizing x t with
  | zero => exact (straight hx ht).le
  | succ n ih =>
    by_cases h : T.ColBy x t
    · rw [Table.flowN,ite_eq_left h]
      have hp := (T.post_mem_Omega h.1 hx).2.1
      refine (dist_triangle _ (T.post x).1 _).trans ?_
      have he : dist x.1 (T.post x).1 = T.tau1 x := by
        rw [Table.post_fst h.1,straight hx (Table.tau1_nonneg _)]
      rw [he]
      linarith [ih hp (sub_nonneg.mpr h.2)]
    rw [Table.flowN,ite_eq_right h]
    exact (straight hx ht).le

/-- Unit speed bounds displacement for nonnegative times. -/
theorem position (h : T.FiniteHorizon) (hx : ‖x.2‖ = 1) (ht : 0 ≤ t) :
    dist x.1 (T.flow t x).1 ≤ t := by
  obtain ⟨n,hn⟩ := Table.exists_settled h hx t
  rw [Table.flow_eq_flowN hn]
  exact position_steps n hx ht

/-- With a collision, both endpoints lie within the elapsed
time of the scatterer set. The endpoint can itself be a collision. -/
theorem endpoints (h : T.FiniteHorizon) (hx : ‖x.2‖ = 1) (hc : T.ColBy x t) :
    infDist x.1 T.scatterers ≤ t ∧ infDist (T.flow t x).1 T.scatterers ≤ t := by
  have hp := Table.post_mem_MPos hc.1 hx
  obtain ⟨i,z,he,_⟩ := hp.2
  have hm : (T.post x).1 ∈ T.scatterers := by
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,?_⟩⟩
    change dist (T.post x).1 (T.ctr i z) ≤ T.radius i
    exact (dist_eq_norm _ _).trans_le he.le
  constructor
  · refine (infDist_le_dist_of_mem hm).trans ?_
    rw [Table.post_fst hc.1,straight hx (Table.tau1_nonneg _)]
    exact hc.2
  obtain ⟨n,hn⟩ := Table.exists_settled h hp.1 (t - T.tau1 x)
  refine (infDist_le_dist_of_mem hm).trans ?_
  rw [Table.flow_of_colBy hc hn,dist_comm]
  exact (position h hp.1 (sub_nonneg.mpr hc.2)).trans (sub_le_self _ (Table.tau1_nonneg _))

/-- If either endpoint is farther than the flight length from
all obstacles, the entire state moves by at most the elapsed time. -/
theorem free (h : T.FiniteHorizon) (hx : ‖x.2‖ = 1) (ht : 0 ≤ t)
    (he : t < infDist x.1 T.scatterers ∨ t < infDist (T.flow t x).1 T.scatterers) :
    dist x (T.flow t x) ≤ t := by
  have hn : ¬T.ColBy x t := by
    intro hc
    obtain ⟨h₁,h₂⟩ := endpoints h hx hc
    exact he.elim (not_lt.mpr h₁) (not_lt.mpr h₂)
  rw [Prod.dist_eq]
  refine max_le (position h hx ht) ?_
  rw [Table.flow_eq_flow0 hn]
  exact (dist_self x.2).trans_le ht

/-- Periodicity of the boundary distance. -/
theorem periodic (h : T.FiniteHorizon) (q : E3) (z : Fin 3 → ℤ) :
    infDist (q + lattice z) T.scatterers = infDist q T.scatterers := by
  have aux (q : E3) (z : Fin 3 → ℤ) :
      infDist (q + lattice z) T.scatterers ≤ infDist q T.scatterers := by
    apply (le_infDist (Spheres.nonempty h)).mpr
    intro y hy
    exact (infDist_le_dist_of_mem (T.scatterers_add_lattice hy z)).trans_eq
      (dist_add_right _ _ _)
  refine le_antisymm (aux q z) ?_
  simpa only [add_assoc,← lattice_add,add_neg_cancel,lattice_zero,add_zero] using
    aux (q + lattice z) (-z)

/-- Both traces belong to the closed phase space. -/
def states (T : Table) := T.config ×ˢ Metric.sphere (0:E3) 1

/-- Outgoing states are physical. -/
theorem physical (hx : x ∈ T.Omega) : x ∈ states T :=
  ⟨hx.1,show dist x.2 0 = 1 by rw [dist_zero_right,hx.2.1]⟩

/-- The position restriction and sphere area are supported
on physical states. -/
theorem full_states (T : Table) : ∀ᵐ x ∂flowVolume T, x ∈ states T := by
  have hm : MeasurableSet T.scatterers :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_closedBall
  let m := (volume : Measure E3).restrict (freeCell T)
  have hq : ∀ᵐ q ∂m, q ∈ T.config := by
    refine ae_restrict_of_forall_mem ?_ ?_
    · change MeasurableSet ({q : E3 | ∀ i, 0 ≤ q i ∧ q i < 1} ∩ T.scatterersᶜ)
      refine MeasurableSet.inter ?_ hm.compl
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_le measurable_const (show Measurable (fun x : E3 => x i) by fun_prop)).inter
        (measurableSet_lt (show Measurable (fun x : E3 => x i) by fun_prop) measurable_const)
    · exact fun _ h hc => h.2 (interior_subset hc)
  have h₁ := Measure.ae_smul_measure hq (m univ)⁻¹
  have h₂ := Measure.ae_smul_measure ae_area (area univ)⁻¹
  unfold flowVolume
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
    Measure.quasiMeasurePreserving_snd.ae h₂] with x hx hy
  exact ⟨hx,show dist x.2 0 = 1 by rw [dist_zero_right]; exact hy⟩

variable {M : Type} [MetricSpace M] {π : E3 × E3 → M}

/-- The quotient metric on physical states. -/
def QuotientMetric (T : Table) (π : E3 × E3 → M) : Prop :=
  ∀ x ∈ states T, ∀ y ∈ states T, dist (π x) (π y) = ⨅ z, dist x (tshift z y)

/-- Taking the unshifted representative gives an upper bound. -/
theorem quotient_bound (hm : QuotientMetric T π) {y : E3 × E3}
    (hx : x ∈ states T) (hy : y ∈ states T) :
    dist (π x) (π y) ≤ dist x y := by
  rw [hm x hx y hy]
  have h : tshift 0 y = y := by simp [tshift,lattice_zero]
  exact (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ 0).trans_eq
    (congrArg (dist x) h)

/-- The Euclidean distance to the scatterers descends to
a Lipschitz function on the quotient. -/
theorem quotient_distance (h : T.FiniteHorizon) (hm : QuotientMetric T π)
    (hs : π '' states T = univ) :
    ∃ d : M → ℝ, LipschitzWith 1 d ∧ ∀ x ∈ states T, d (π x) = infDist x.1 T.scatterers := by
  have h₁ (x) (hx : x ∈ states T) (y) (hy : y ∈ states T) :
      dist (infDist x.1 T.scatterers) (infDist y.1 T.scatterers) ≤ dist (π x) (π y) := by
    rw [hm x hx y hy]
    apply le_ciInf
    intro z
    have hl := (lipschitz_infDist_pt T.scatterers).dist_le_mul x.1 (y.1 + lattice z)
    rw [periodic h,NNReal.coe_one,one_mul] at hl
    rw [Prod.dist_eq]
    exact hl.trans (le_max_left _ _)
  have hr (y : M) : ∃ x ∈ states T, π x = y := by
    change y ∈ π '' states T
    rw [hs]
    trivial
  choose v hv he using hr
  refine ⟨fun y => infDist (v y).1 T.scatterers,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [he,NNReal.coe_one,one_mul] using h₁ _ (hv x) _ (hv y)
  intro x hx
  have hh := h₁ _ (hv (π x)) _ hx
  rw [he,dist_self] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

end Flows.Billiards3D.FlightLayer
