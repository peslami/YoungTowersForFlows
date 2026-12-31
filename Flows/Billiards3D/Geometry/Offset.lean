import Flows.Billiards3D.Geometry.Orbit

/-! # The section after a quarter of the shortest flight -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table}

/-- A flight no longer than the distance between spheres.
The line of centers meets the second sphere after crossing the gap.
Another sphere may be hit earlier. -/
theorem flight_between {i j : Fin T.k} {z u : Fin 3 → ℤ} (hne : (i,z) ≠ (j,u)) :
    ∃ x ∈ T.M, T.HasCol x ∧
      T.tau1 x ≤ ‖T.ctr i z - T.ctr j u‖ - (T.radius i + T.radius j) := by
  let y := T.ctr j u - T.ctr i z
  have hi := T.radius_pos i
  have hj := T.radius_pos j
  have hs : T.radius i + T.radius j < ‖y‖ := by
    unfold y
    rw [norm_sub_rev,← dist_eq_norm]
    exact T.disjoint i j z u hne
  have hy := (add_pos hi hj).trans hs
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']
  have hv' : ‖y‖ • v = y := by
    unfold v
    rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  let x : E3 × E3 := (T.ctr i z + T.radius i • v,v)
  have hx : x ∈ T.M := by
    refine ⟨hv,i,z,?_,?_⟩
    · change ‖T.ctr i z + T.radius i • v - T.ctr i z‖ = _
      rw [add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hi]
    change 0 ≤ ⟪v,T.ctr i z + T.radius i • v - T.ctr i z⟫
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    positivity
  let t := ‖y‖ - (T.radius i + T.radius j)
  have he : x.1 + t • x.2 - T.ctr j u = -(T.radius j • v) := by
    change T.ctr i z + T.radius i • v + t • v - T.ctr j u = _
    unfold t
    rw [sub_smul,add_smul,hv']
    unfold y
    abel
  have hc : T.IsCol x j u t := by
    refine ⟨sub_pos.mpr hs,?_,?_⟩
    · rw [he,norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hj]
    rw [he,inner_neg_right,real_inner_smul_right]
    change -(T.radius j * ⟪v,v⟫) < 0
    rw [real_inner_self_eq_norm_sq,hv]
    exact neg_neg_of_pos (by positivity)
  refine ⟨x,hx,⟨t,j,u,hc⟩,?_⟩
  rw [norm_sub_rev]
  exact Table.tau1_le hc

/-- Offset le. -/
theorem offset_le {x : E3 × E3} (hx : x ∈ T.M) (hc : T.HasCol x) :
    4 * offset T ≤ T.tau1 x := by
  unfold offset
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  refine csInf_le ⟨0,?_⟩ ⟨x,hx,hc,rfl⟩
  rintro _ ⟨x',_,hx',rfl⟩
  exact (Table.tau1_pos hx').le

/-- A positive canonical section offset. -/
theorem offset_pos (hT : T.FiniteHorizon) : 0 < offset T := by
  have hv : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp
  obtain ⟨_,ht⟩ := hT 0 _ hv
  obtain ⟨i,_⟩ := mem_iUnion.mp (interior_subset ht)
  obtain ⟨x,hx,hc,_⟩ := flight_between (T := T) (i := i) (j := i) (z := 0)
    (u := fun _ => 1) (by
      intro h
      have := congrFun (congrArg Prod.snd h) 0
      change (0:ℤ) = 1 at this
      contradiction)
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  refine div_pos (hd.1.trans_le (le_csInf ⟨_,x,hx,hc,rfl⟩ ?_)) (by norm_num)
  rintro _ ⟨x',hx',hc',rfl⟩
  exact hd.le_tau1 hx' hc'

/-- The exact section parameter is admissible. -/
theorem offset_separation (hT : T.FiniteHorizon) : T.SepBound (4 * offset T) := by
  refine ⟨mul_pos (by norm_num) (offset_pos hT),fun i j z u hne => ?_⟩
  obtain ⟨x,hx,hc,ht⟩ := flight_between hne
  linarith only [offset_le hx hc,ht]

/-- Offset lt. -/
theorem offset_lt (hT : T.FiniteHorizon) : offset T < 4 * offset T := by
  linarith only [offset_pos hT]

namespace Orbit
variable (w : Orbit T)

/-- Shifted. -/
theorem shifted (hT : T.FiniteHorizon) (i : ℤ) : w.atSection i = flow0 (offset T) (w.col i) :=
  (offset_separation hT).flow_eq (offset_lt hT) (Table.MPos_subset_M (w.outgoing i))

/-- On section. -/
theorem on_section (i : ℤ) : w.atSection i ∈ T.Sigma (offset T) :=
  ⟨_,Table.MPos_subset_M (w.outgoing i),rfl⟩

/-- In model. -/
theorem in_model (hT : T.FiniteHorizon) (i : ℤ) :
    w.atSection i ∈ T.config ×ˢ Metric.sphere (0 : E3) 1 := by
  have ho := Table.sigma_subset_Omega (offset_pos hT).le (w.on_section i)
  exact ⟨ho.1,by rw [Metric.mem_sphere,dist_zero_right]; exact ho.2.1⟩

/-- One collision on the section at the canonical offset. -/
theorem shifted_step (hT : T.FiniteHorizon) (i : ℤ) :
    T.Fb (offset T) (w.atSection i) = w.atSection (i+1) := by
  unfold atSection
  rw [(offset_separation hT).Fb_flow (offset_pos hT).le (offset_lt hT)
    (Table.MPos_subset_M (w.outgoing i)) (w.hit i),w.step]

/-- Shifted iterate. -/
theorem shifted_iterate (hT : T.FiniteHorizon) (i : ℤ) (n : ℕ) :
    (T.Fb (offset T))^[n] (w.atSection i) = w.atSection (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,w.shifted_step hT,Nat.cast_succ,add_assoc]

end Orbit
end Flows.Billiards3D.Section
end
