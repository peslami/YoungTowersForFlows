import Flows.Billiards3D.Exchange.Limit
import Flows.Billiards3D.Exchange.Trigger

/-! # Compactness of marked flights without clearance assumptions
Adapt the product argument from Exchange.Canonical to an arbitrary bounded
central lift. The limit may have tangent marks or unmarked tangent contacts.
-/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

theorem contact_subseq (hT : T.FiniteHorizon) {R : ℝ} (hb : ∀ n, ‖(a n).q 0‖ ≤ R) :
    ∃ (x : Positions) (z : Word T) (φ : ℕ → ℕ), StrictMono φ ∧ Converges (a ∘ φ) x z := by
  obtain ⟨L,hL⟩ := Orbit.speed_bound hT
  let f (i : ℤ) := R + i.natAbs*L
  have h (n : ℕ) (i : ℤ) : dist ((a n).q i) 0 ≤ f i := by
    induction i using Int.induction_on with
    | zero => simpa [f] using hb n
    | succ j ih =>
      refine (dist_triangle _ ((a n).q j) _).trans ((add_le_add (hL _ _) ih).trans_eq ?_)
      unfold f
      rw [show ((j:ℤ)+1).natAbs = (j:ℤ).natAbs + 1 by omega]
      push_cast
      ring
    | pred j ih =>
      have hv := hL (a n) (-(j:ℤ)-1)
      rw [sub_add_cancel,dist_comm] at hv
      refine (dist_triangle _ ((a n).q (-(j:ℤ))) _).trans ((add_le_add hv ih).trans_eq ?_)
      unfold f
      rw [show (-(j:ℤ)-1).natAbs = (-(j:ℤ)).natAbs + 1 by omega]
      push_cast
      ring
  have hc := isCompact_pi_infinite (fun i => isCompact_closedBall (0:E3) (f i))
  obtain ⟨x,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun n => (a n).q)
    (fun n i => Metric.mem_closedBall.mpr (h n i))
  obtain ⟨z,hz⟩ := Orbit.labels (a := a ∘ φ) (tendsto_pi_nhds.mp ht)
  exact ⟨x,z,φ,hφ,tendsto_pi_nhds.mp ht,hz⟩

namespace Converges
variable (h : Converges a x z)
include h

theorem state_limit (i : ℤ) :
    Tendsto (fun n => (a n).col i) atTop (𝓝 (state x i)) :=
  (h.position i).prodMk_nhds (h.direction i)

theorem outside (i : ℤ) {t : ℝ} (ht : t ∈ Icc 0 (length x i)) :
    x i + t • velocity x i ∈ T.config := by
  apply Table.mem_config_iff.mpr
  intro j v
  have hc : Tendsto (fun n => min t ((a n).length i)) atTop (𝓝 t) :=
    by simpa only [min_eq_left ht.2] using (tendsto_const_nhds (x := t)).min (h.time i)
  apply ge_of_tendsto' (((h.position i).add (hc.smul (h.direction i))).sub
    (tendsto_const_nhds (x := T.ctr j v))).norm
  intro n
  rcases lt_or_ge t ((a n).length i) with hl|hl
  · have hy := Table.M_subset_Omega (Table.MPos_subset_M ((a n).outgoing i))
    have he := Table.flow0_mem_Omega hy ht.1 (fun hh => hl.not_ge hh.2)
    simp only [min_eq_left hl.le]
    exact Table.mem_config_iff.mp he.1 j v
  · simp only [min_eq_right hl,← (a n).flight i]
    exact Table.mem_config_iff.mp (Table.M_subset_Omega
      (Table.MPos_subset_M ((a n).outgoing (i+1)))).1 j v

/-- A zero of squared distance excess inside a flight is a minimum.
Test one shorter step against the sign of the directional derivative. -/
theorem interior_tangent {t : ℝ} (ht : t ∈ Ioo 0 (length x i)) (b : Label T)
    (hs : ‖x i + t • velocity x i - T.ctr b.1 b.2‖ = T.radius b.1) :
    ⟪velocity x i,x i + t • velocity x i - T.ctr b.1 b.2⟫ = 0 := by
  let q := x i + t • velocity x i - T.ctr b.1 b.2
  let d := ⟪velocity x i,q⟫
  have key (s : ℝ) (hs' : t+s ∈ Icc 0 (length x i)) : 0 ≤ 2*s*d + s^2 := by
    have he := Table.mem_config_iff.mp (h.outside i hs') b.1 b.2
    rw [show x i + (t+s) • velocity x i - T.ctr b.1 b.2 = q + s • velocity x i by
      unfold q; rw [add_smul]; abel] at he
    have hh := pow_le_pow_left₀ (T.radius_pos _).le he 2
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (velocity x i) q,norm_smul,
      velocity_unit (h.positive _),mul_one,Real.norm_eq_abs,sq_abs] at hh
    have hq : ‖q‖ = T.radius b.1 := hs
    rw [hq] at hh
    unfold d
    linarith only [hh]
  change d = 0
  rcases lt_trichotomy d 0 with hn|he|hp
  · let s := min (-d) (length x i - t)
    have hh : 0 < s := lt_min (neg_pos.mpr hn) (sub_pos.mpr ht.2)
    have hl : s ≤ -d := min_le_left _ _
    have hr : s ≤ length x i - t := min_le_right _ _
    have hk := key s ⟨by linarith [ht.1],by linarith⟩
    nlinarith only [hk,mul_neg_of_pos_of_neg hh (show 2*d+s < 0 by linarith)]
  · exact he
  · let s := min d t
    have hh : 0 < s := lt_min hp ht.1
    have hl : s ≤ d := min_le_left _ _
    have hr : s ≤ t := min_le_right _ _
    have hk := key (-s) ⟨by linarith,by linarith [ht.2]⟩
    nlinarith only [hk,mul_pos hh (show 0 < 2*d-s by linarith)]

theorem no_skip {t : ℝ} (j : Fin T.k) (v : Fin 3 → ℤ) (hc : T.IsCol (state x i) j v t) :
    length x i ≤ t :=
  le_of_not_gt fun ht => hc.2.2.ne (h.interior_tangent ⟨hc.1,ht⟩ (j,v) hc.2.1)

theorem straight (i : ℤ) (ht : ⟪velocity x i,T.nrm (x (i+1))⟫ = 0) :
    velocity x (i+1) = velocity x i := by
  rw [h.reflection i,ht,mul_zero,zero_smul,sub_zero]

end Converges

end Flows.Billiards3D.Section.Polygon
end
