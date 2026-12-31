import Flows.Billiards3D.Flow.Action

/-! # Lattice translations of billiard trajectories -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


variable {v : Fin 3 → ℤ}

-- The next five translation lemmas are adapted from Billiard3D/FirstEncounter/FirstShift.lean, lines 86–121 (Apache 2.0).
/-- Translation preserves the collision condition. -/
theorem hasCol_tshift {x : E3 × E3} : T.HasCol (tshift v x) ↔ T.HasCol x := by
  rw [HasCol, HasCol, colSet_tshift]

/-- Translation preserves collision by a given time. -/
theorem colBy_tshift {x : E3 × E3} : T.ColBy (tshift v x) t ↔ T.ColBy x t := by
  rw [ColBy, ColBy, hasCol_tshift, tau1_tshift]

/-- Translation preserves the settled condition. -/
theorem settled_tshift (n : ℕ) : ∀ (t : ℝ) (x : E3 × E3),
    T.Settled n t (tshift v x) ↔ T.Settled n t x := by
  induction n with
  | zero => exact fun t x => not_congr colBy_tshift
  | succ n ih =>
    intro t x
    have e : T.post (tshift v x) = tshift v (T.post x) := F_tshift v x
    show (T.ColBy _ t → T.Settled n _ _) ↔ (T.ColBy x t → T.Settled n _ _)
    rw [colBy_tshift, tau1_tshift, e, ih]

/-- The finite-step flow commutes with lattice translations. -/
theorem flowN_tshift (n : ℕ) : ∀ (t : ℝ) (x : E3 × E3),
    T.flowN n t (tshift v x) = tshift v (T.flowN n t x) := by
  induction n with
  | zero => exact fun t x => flow0_tshift t v x
  | succ n ih =>
    intro t x
    have e : T.post (tshift v x) = tshift v (T.post x) := F_tshift v x
    by_cases h : T.ColBy x t
    · simp only [flowN, ite_eq_left h, ite_eq_left (colBy_tshift.2 h), tau1_tshift, e, ih]
    · simp only [flowN, ite_eq_right h, ite_eq_right (mt colBy_tshift.1 h), flow0_tshift]

/-- The flow commutes with the translations by `ℤ³`. -/
theorem flow_tshift (t : ℝ) (x : E3 × E3) : T.flow t (tshift v x) = tshift v (T.flow t x) := by
  have e : ∀ n, T.Settled n t (tshift v x) = T.Settled n t x :=
    fun n => propext (settled_tshift n t x)
  by_cases h : ∃ n, T.Settled n t x
  · obtain ⟨n, hn⟩ := h
    rw [flow_eq_flowN hn, flow_eq_flowN ((settled_tshift n t x).2 hn), flowN_tshift]
  · have h' : ¬ ∃ n, T.Settled n t (tshift v x) := by simpa only [e] using h
    rw [flow, flow, dite_eq_right h, dite_eq_right h']

/-- Reversal commutes with each translation. -/
theorem rev_shift : rev T (tshift v x) = tshift v (rev T x) := by
  by_cases h : x ∈ T.MPos
  · rw [rev_pos (mem_MPos_tshift.mpr h), rev_pos h, star_tshift (MPos_subset_M h)]
  · rw [rev_off (mt mem_MPos_tshift.mp h), rev_off h]
    rfl

/-- Signed motion commutes with each translation. -/
theorem act_shift : act T t (tshift v x) = tshift v (act T t x) := by
  unfold act
  split_ifs <;> simp only [rev_shift,flow_tshift]

/-- Config shift. -/
theorem config_shift {q : E3} : q + lattice v ∈ T.config ↔ q ∈ T.config := by
  change q + lattice v ∉ interior T.scatterers ↔ q ∉ interior T.scatterers
  apply not_congr
  refine ⟨fun h => ?_,fun h => T.interior_scatterers_add_lattice h v⟩
  have h' := T.interior_scatterers_add_lattice h (0 - v)
  rw [lattice_sub, lattice_zero, zero_sub, add_neg_cancel_right] at h'
  exact h'

/-- The boundary convention is independent of the lift. -/
theorem omega_shift : tshift v x ∈ T.Omega ↔ x ∈ T.Omega := by
  have h := exists_obs_tshift (T := T) (q := x.1) (v := v)
    (P := fun i a => ‖a‖ = T.radius i ∧ ¬ 0 ≤ ⟪x.2,a⟫)
  have e := not_congr h
  push Not at e
  simp only [Omega, mem_ofPred_eq, tshift, config_shift, e]

end Flows.Billiards3D.Motion
