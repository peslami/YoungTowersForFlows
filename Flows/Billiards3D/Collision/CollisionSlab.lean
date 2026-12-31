import Flows.Billiards3D.Collision.CollisionScale

/-! # CollisionSlab -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace Gradient
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {ℓ : StdPair} {i : Fin T.k} {z : Fin 3 → ℤ} {s : ℝ}

/-- The union of lifted slabs used in Lemmas 20.5(i) and 22.4.
The signed coordinate used by CCL is the negative of the forward projection. -/
def Slab (T : Table) (P : Params) (s : ℝ) : Set (E3 × E3) :=
  {x | ∃ (i : Fin T.k) (z : Fin 3 → ℤ), |tanH (T.ctr i z) (T.radius i) x| ≤ s ∧
    -(P.τmax + T.radius i + 2 * P.sf) ≤ tanS (T.ctr i z) x ∧ tanS (T.ctr i z) x ≤ P.sf / 2}

/-- The slab uses the squared impact parameter of Lemma 20.2. -/
theorem impact {x : E3 × E3} (hx : ‖x.2‖ = 1) (c : E3) (r : ℝ) :
    tanH c r x = ‖x.1 - c‖ ^ 2 - ⟪c - x.1, x.2⟫ ^ 2 - r ^ 2 ∧
    tanS c x = -⟪c - x.1, x.2⟫ := by
  have eq : tanS c x = -⟪c - x.1, x.2⟫ := by
    rw [tanS, ← neg_sub c, inner_neg_left]
  rw [tanH_eq hx, eq, neg_sq]
  exact ⟨rfl, rfl⟩

/-- The full union over lifts is Borel. -/
theorem slab_measurable : MeasurableSet (Slab T P s) := by
  unfold Slab
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun z => ?_
  have hc : Continuous (tanS (T.ctr i z)) := by unfold tanS; fun_prop
  have he : Continuous (tanH (T.ctr i z) (T.radius i)) := by
    unfold tanH tanPerp
    fun_prop
  exact (measurableSet_le he.abs.measurable measurable_const).inter
    ((measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_le hc.measurable measurable_const))

/-- The projection interval and the radial bound put the centre
within a fixed distance of the original graph point. -/
theorem ctr_distance (h : T.Adm P) (hp : T.IsPair P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D)
    (hs : s ≤ 1) (he : |tanH (T.ctr i z) (T.radius i) (T.xf P.sf ℓ.toStdGraph ξ)| ≤ s)
    (hl : -(P.τmax + T.radius i + 2 * P.sf) ≤ tanS (T.ctr i z) (T.xf P.sf ℓ.toStdGraph ξ))
    (hu : tanS (T.ctr i z) (T.xf P.sf ℓ.toStdGraph ξ) ≤ P.sf / 2) :
    ‖ℓ.pos ξ - T.ctr i z‖ ≤ radius P.toTableConst - 1 := by
  obtain ⟨h1, h2, -, -⟩ := hp.flat_point h hξ
  have hv : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  let y := ℓ.phase ξ
  let c := T.ctr i z
  let t := T.back y
  have hx : T.xf P.sf ℓ.toStdGraph ξ = flow0 (P.sf - t) y := rfl
  rw [hx, tanH_flow0 hv] at he
  rw [hx, tanS_flow0 hv] at hl hu
  have hr := T.rmin_pos.trans_le (T.rmin_le i)
  have hr' := h.const.radius_le i
  have ht := P.τmax_pos
  have hsf := P.sf_pos
  have hy : ‖tanPerp c y‖ ≤ T.radius i + 1 := by
    have : ‖tanPerp c y‖ ^ 2 - (T.radius i)^2 ≤ 1 := (le_abs_self _).trans (he.trans hs)
    nlinarith
  have hy' : |tanS c y| ≤ 2 * P.τmax + T.radius i + 2 * P.sf := by
    change P.sf ≤ t at h1
    change t ≤ P.τmax at h2
    change -(P.τmax + T.radius i + 2 * P.sf) ≤ tanS c y + (P.sf - t) at hl
    change tanS c y + (P.sf - t) ≤ P.sf / 2 at hu
    rw [abs_le]
    constructor <;> linarith
  have eq : ℓ.pos ξ - T.ctr i z = tanPerp c y + tanS c y • y.2 := by
    rw [tanPerp, sub_add_cancel]; rfl
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, show ‖y.2‖ = 1 from hv, mul_one, Real.norm_eq_abs, radius]
  linarith

/-- The lower gradient bound on a slab follows from the
half-offset margin. Adapted from Billiard3D FirstEncounter/TangencyMass.lean (Apache License 2.0),
lines 102–134, with the projection inequality imposed directly. -/
theorem slope (hT : T.Adm P) (h : T.IsPair P ℓ) {ξ : E2} (hξ : ξ ∈ ℓ.D)
    (hs : s ≤ 3 / 4 * T.rmin ^ 2)
    (he : |tanH (T.ctr i z) (T.radius i) (T.xf P.sf ℓ.toStdGraph ξ)| ≤ s)
    (hu : tanS (T.ctr i z) (T.xf P.sf ℓ.toStdGraph ξ) ≤ P.sf / 2) :
    T.massm P.toTableConst ≤ ‖∇ (T.hAt ℓ.toStdGraph i z) ξ‖ := by
  have hs0 := P.sf_pos
  have hτ := P.τmax_pos
  obtain ⟨h1, h2, -, h4⟩ := h.flat_point hT hξ
  have hG := h.std.isGen.graph.contDiffAt_of_mem hξ
  have hvel : ‖(ℓ.phase ξ).2‖ = 1 := ℓ.norm_vel ξ
  let t := T.back (ℓ.phase ξ)
  have hx : T.xf P.sf ℓ.toStdGraph ξ = flow0 (P.sf - t) (ℓ.phase ξ) := rfl
  rw [hx, tanH_flow0 hvel] at he
  rw [hx, tanS_flow0 hvel] at hu
  change P.sf ≤ t at h1
  change t ≤ P.τmax at h2
  have ht0 : 0 < t := hs0.trans_le h1
  let θ := P.sf / (2 * P.τmax)
  have hθ0 : 0 < θ := by unfold θ; positivity
  have hθt : θ * t ≤ P.sf / 2 := by
    calc θ * t ≤ θ * P.τmax := mul_le_mul_of_nonneg_left h2 hθ0.le
      _ = _ := by unfold θ; field_simp
  have hθ1 : θ ≤ 1 := by unfold θ; rw [div_le_one (by positivity)]; linarith
  have k1 := mul_norm_tanPerp_le (c := T.ctr i z) (y := ℓ.phase ξ)
    (B := (ℓ.B ξ : E3 →ₗ[ℝ] E3)) hvel
    (fun _ hv => h.std.isGen.graph.B_nonneg P.a_pos.le hξ hv) ht0 hθ1 h4 (by linarith)
  have k2 := two_mul_impactW_le (T := T) (i := i) (z := z) hG
  have k3 : T.radius i / 2 ≤ ‖tanPerp (T.ctr i z) (ℓ.phase ξ)‖ := by
    refine norm_tanPerp_ge (he.trans ?_)
    linarith [pow_le_pow_left₀ T.rmin_pos.le (T.rmin_le i) 2]
  have k4 := mul_le_mul_of_nonneg_left k3 hθ0.le
  have k5 := mul_le_mul_of_nonneg_left (T.rmin_le i) hθ0.le
  have k6 : ‖tanW (T.ctr i z) (ℓ.B ξ : E3 →ₗ[ℝ] E3) (ℓ.phase ξ)‖ =
      ‖T.impactW ℓ.toStdGraph i z ξ‖ := rfl
  rw [k6] at k1
  change θ * T.rmin ≤ _
  linarith

end Flows.Billiards3D.Collision
