import Flows.Billiards3D.Collision.CollisionSlab

/-! # Tangency slabs for the whole longitudinal window

Adapted from Billiard3D FirstEncounter/TangencyMass.lean (Apache License 2.0)
(lines 178–255), using a centre bound for the whole longitudinal window -/

open Billiard3D Billiard3D.Table MeasureTheory Set Gradient
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {Nc : ℕ} {B s : ℝ} {ℓ : StdPair}

/-- A single ball contributes at most its slab width times the
boundary bound divided by the lower bound for the gradient. -/
theorem one_slab_of_std (h : T.Adm P) (hp : P.IsStdPairOf T ℓ) (ha : Small T P)
    (i : Fin T.k) (z : Fin 3 → ℤ) (hs : 0 < s)
    (hR : ∀ ξ ∈ ℓ.D, ‖ℓ.pos ξ - T.ctr i z‖ ≤ radius P.toTableConst) :
    ℓ.chartMeas {ξ | ξ ∈ ℓ.D ∧ |T.hAt ℓ.toStdGraph i z ξ| ≤ s ∧
      T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖} ≤
      ENNReal.ofReal (16 / T.massm P.toTableConst * s * ℓ.bdry) := by
  let S := {ξ | ξ ∈ ℓ.D ∧ |T.hAt ℓ.toStdGraph i z ξ| ≤ s ∧
      T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖}
  rcases S.eq_empty_or_nonempty with h0 | ⟨ξ₀, hξ₀, -, hg⟩
  · change ℓ.chartMeas S ≤ _
    rw [h0, measure_empty]
    exact zero_le
  have hG := hp.isGen
  have hr : 0 < radius P.toTableConst := by
    have := P.sf_pos
    have := P.τmax_pos
    have := P.κ_pos
    unfold radius
    positivity
  have key := tangent_slab_mass h.const hp ha.bounds.distE_le hr
    (T.massm_pos _) hR ha.slope hξ₀ hg (show 0 < 2 * s by positivity)
  let V := {ξ | ξ ∈ ℓ.D ∧ -(2 * s) < T.hAt ℓ.toStdGraph i z ξ ∧
    T.hAt ℓ.toStdGraph i z ξ < 2 * s}
  have hv : MeasurableSet V :=
    ((continuousOn_hAt hG).isOpen_inter_preimage hG.graph.isOpen isOpen_Ioo).measurableSet
  have sub : S ⊆ V := by
    intro ξ hξ
    have hx := abs_le.mp hξ.2.1
    exact ⟨hξ.1, by linarith [hx.1], by linarith [hx.2]⟩
  refine (measure_mono sub).trans ?_
  have hd : V ⊆ ℓ.D := fun _ hx => hx.1
  rw [StdPair.chartMeas, withDensity_apply _ hv, Measure.restrict_restrict hv, inter_eq_left.mpr hd]
  refine key.trans (le_of_eq ?_)
  congr 1
  ring

/-- A single slab on an inherited front. -/
theorem one_slab (h : T.Adm P) (hp : T.IsPair P ℓ) (ha : Small T P)
    (i : Fin T.k) (z : Fin 3 → ℤ) (hs : 0 < s)
    (hR : ∀ ξ ∈ ℓ.D, ‖ℓ.pos ξ - T.ctr i z‖ ≤ radius P.toTableConst) :
    ℓ.chartMeas {ξ | ξ ∈ ℓ.D ∧ |T.hAt ℓ.toStdGraph i z ξ| ≤ s ∧
      T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖} ≤
      ENNReal.ofReal (16 / T.massm P.toTableConst * s * ℓ.bdry) := by
  exact one_slab_of_std h hp.std ha i z hs hR

/-- A finite union bound for a measured set covered by
regular slabs, without a condition on the ancestry of the front. -/
theorem regular_slab (h : T.Adm P) (ha : Small T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ, P.IsStdPairOf T ℓ → ∀ s : ℝ, 0 < s → ∀ S : Set E2,
      (∀ ξ ∈ ℓ.D, ξ ∈ S → ∃ (i : Fin T.k) (z : Fin 3 → ℤ),
        ‖ℓ.pos ξ - T.ctr i z‖ ≤ radius P.toTableConst - 1 ∧
        |T.hAt ℓ.toStdGraph i z ξ| ≤ s ∧
        T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖) →
      ℓ.chartMeas S ≤ ENNReal.ofReal (K * s * ℓ.bdry) := by
  classical
  obtain ⟨N, hN⟩ := T.exists_card_near (radius P.toTableConst)
  have hm := T.massm_pos P.toTableConst
  refine ⟨N * (16 / T.massm P.toTableConst), by positivity, ?_⟩
  intro ℓ hp s hs S hS
  obtain ⟨F, hF, hcov⟩ := hN ℓ.center
  have hg := hp.isGen.graph
  let Q : Fin T.k × (Fin 3 → ℤ) → Set E2 := fun b =>
    {ξ | ‖ℓ.center - T.ctr b.1 b.2‖ ≤ radius P.toTableConst - 1/2 ∧
      ξ ∈ ℓ.D ∧ |T.hAt ℓ.toStdGraph b.1 b.2 ξ| ≤ s ∧
      T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph b.1 b.2) ξ‖}
  have cover : ∀ᵐ ξ ∂ℓ.chartMeas, ξ ∈ S → ξ ∈ ⋃ b ∈ F, Q b := by
    filter_upwards [hp.isGen.ae_chartMeas] with ξ hξ hsl
    obtain ⟨i,z,hdist,he,hslope⟩ := hS ξ hξ hsl
    have hc : ‖ℓ.center - T.ctr i z‖ ≤ radius P.toTableConst - 1/2 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub ℓ.center (ℓ.pos ξ) (T.ctr i z),
        norm_sub_rev ℓ.center (ℓ.pos ξ), hg.dist_lt hξ, ha.bounds.le_half]
    exact mem_iUnion₂.mpr ⟨(i,z), hcov _ (by dsimp; linarith), hc, hξ, he, hslope⟩
  let U := ENNReal.ofReal (16 / T.massm P.toTableConst * s * ℓ.bdry)
  have hone : ∀ b ∈ F, ℓ.chartMeas (Q b) ≤ U := by
    intro b _
    by_cases hc : ‖ℓ.center - T.ctr b.1 b.2‖ ≤ radius P.toTableConst - 1/2
    · refine (measure_mono (fun ξ (hx : ξ ∈ Q b) => hx.2)).trans (one_slab_of_std h hp ha b.1 b.2 hs ?_)
      intro ξ hξ
      linarith [norm_sub_le_norm_sub_add_norm_sub (ℓ.pos ξ) ℓ.center (T.ctr b.1 b.2),
        hg.dist_lt hξ, ha.bounds.le_half]
    · have e : Q b = ∅ := eq_empty_of_forall_notMem fun _ hx => hc hx.1
      rw [e, measure_empty]
      exact zero_le
  calc
    _ ≤ ℓ.chartMeas (⋃ b ∈ F, Q b) := measure_mono_ae cover
    _ ≤ ∑ b ∈ F, ℓ.chartMeas (Q b) := measure_biUnion_finset_le _ _
    _ ≤ F.card • U := Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ N • U := nsmul_le_nsmul_left zero_le hF
    _ = _ := by
      unfold U
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      congr 1
      ring


/-- The number of lifted centres is bounded uniformly in the graph.
The cost of each individual slab is charged to that same graph. -/
theorem pair_slab (h : T.Adm P) (ha : Small T P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ, T.IsPair P ℓ → ∀ s : ℝ, 0 < s → s ≤ 1 →
      s ≤ 3 / 4 * T.rmin ^ 2 →
      T.flatMeas P.sf ℓ (Slab T P s) ≤ ENNReal.ofReal (K * s * ℓ.bdry) := by
  obtain ⟨K,hK,hb⟩ := regular_slab h ha
  refine ⟨K,hK,?_⟩
  intro ℓ hp s hs hs' hs''
  obtain ⟨hme, heq⟩ := hp.flatMeas_map h
  rw [heq, Measure.map_apply_of_aemeasurable hme slab_measurable]
  apply hb ℓ hp.std s hs
  intro ξ hξ hsl
  obtain ⟨i,z,he,hl,hu⟩ := hsl
  refine ⟨i,z,ctr_distance h hp hξ hs' he hl hu,?_,slope h hp hξ hs'' he hu⟩
  have hv : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  have hx : T.xf P.sf ℓ.toStdGraph ξ =
    flow0 (P.sf - T.back (ℓ.phase ξ)) (ℓ.phase ξ) := rfl
  rw [hx,tanH_flow0 hv] at he
  exact he

/-- Sum over the labels with the original coefficients. -/
theorem sum_slab {K : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (hd : ∀ ℓ, T.IsPair P ℓ → T.flatMeas P.sf ℓ (Slab T P s) ≤ ENNReal.ofReal (K * s * ℓ.bdry))
    {G : Coll} (hg : P.IsStdFamily w B G) (hp : ∀ i, T.IsPair P (G.pair i)) :
    T.flatMeasColl P.sf G (Slab T P s) ≤ ENNReal.ofReal (K * (P.δ⁻¹ * B) * s) := by
  have hb := (hg.toIsGenFamily.bdry_le_W w).1.trans hg.W_le
  rw [Table.flatMeasColl, Measure.sum_apply _ slab_measurable]
  calc
    _ ≤ ∑' j, ENNReal.ofReal (K * s) *
        (ENNReal.ofReal (G.p j) * ENNReal.ofReal (G.pair j).bdry) := by
      refine tsum_le_tsum fun j => ?_
      rw [smul_apply, smul_eq_mul, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (hd _ (hp j)) zero_le
    _ ≤ ENNReal.ofReal (K * s) * ENNReal.ofReal (P.δ⁻¹ * B) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hb zero_le
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm K]

/-- Lemma 20.5(i) on the entire support of the tangency cutoff.
The constant works for every positive width and every class-zero measure. -/
theorem slab_bound (h : T.Adm P) (ha : Small T P) (w : WParams) (B : ℝ) (Nc : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ν ∈ T.cls P w B Nc 0, ∀ s : ℝ, 0 < s →
      ν (Slab T P s) ≤ ENNReal.ofReal (C * s) := by
  obtain ⟨K, hK, hpair⟩ := pair_slab h ha
  let d := min 1 (3 / 4 * T.rmin ^ 2)
  have hd : 0 < d := by have := T.rmin_pos; unfold d; positivity
  let C := max 1 (max d⁻¹ (K * (P.δ⁻¹ * B)))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro ν hν s hs
  rcases le_total s d with hsd | hsd
  · obtain ⟨G, hg, hp, eq⟩ := hν.2.2
    rw [zero_mul, Function.iterate_zero, Measure.map_id] at eq
    rw [eq]
    obtain ⟨hs₁, hs₂⟩ := le_min_iff.mp hsd
    exact (sum_slab hK hs (fun ℓ hℓ => hpair ℓ hℓ s hs hs₁ hs₂) hg hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hs.le))
  · have h₁ : d⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h₂ : 1 ≤ C * s := by
      rw [← inv_mul_cancel₀ hd.ne']
      exact mul_le_mul h₁ hsd hd.le ((inv_pos.mpr hd).le.trans h₁)
    have := hν.1
    exact (measure_mono (subset_univ _)).trans (by
      rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h₂)

end Flows.Billiards3D.Collision
