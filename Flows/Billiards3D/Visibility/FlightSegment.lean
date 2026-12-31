import Flows.Billiards3D.Visibility.FlightGap
/-! # Normal segments and strict clearance across a split -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

/-- Retain both endpoint witnesses in the line-of-centers construction. -/
theorem normal_segment (T : Table) {i j : Fin T.k} (hne : i ≠ j) (e : Fin 3 → ℤ) :
    ∃ p ∈ T.MPos, p ∈ T.onO (i,0) ∧ T.IsCol p j e (gap T i (j,e)) := by
  let y := T.ctr j e - T.ctr i 0
  have hi := T.radius_pos i
  have hj := T.radius_pos j
  have hs : T.radius i + T.radius j < ‖y‖ := by
    unfold y
    rw [norm_sub_rev,← dist_eq_norm]
    exact T.disjoint i j 0 e (fun h => hne (congrArg Prod.fst h))
  have hy := (add_pos hi hj).trans hs
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']
  have hv' : ‖y‖ • v = y := by
    unfold v
    rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  let x : E3 × E3 := (T.ctr i 0 + T.radius i • v,v)
  have hq : ‖x.1 - T.ctr i 0‖ = T.radius i := by
    change ‖T.ctr i 0 + T.radius i • v - T.ctr i 0‖ = _
    rw [add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hi]
  have hx : x ∈ T.MPos := by
    refine ⟨hv,i,0,hq,?_⟩
    change 0 < ⟪v,T.ctr i 0 + T.radius i • v - T.ctr i 0⟫
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    positivity
  have he : x.1 + gap T i (j,e) • x.2 - T.ctr j e = -(T.radius j • v) := by
    change T.ctr i 0 + T.radius i • v +
      (‖T.ctr i 0 - T.ctr j e‖ - (T.radius i + T.radius j)) • v - T.ctr j e = _
    rw [norm_sub_rev,sub_smul,add_smul,hv']
    unfold y
    abel
  refine ⟨x,hx,hq,gap_pos hne,?_,?_⟩
  · rw [he,norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hj]
  rw [he,inner_neg_right,real_inner_smul_right]
  change -(T.radius j * ⟪v,v⟫) < 0
  rw [real_inner_self_eq_norm_sq,hv]
  exact neg_neg_of_pos (by positivity)

/-- Every point strictly between the two chosen contacts is outside all
closed obstacles. Even tangential intervention would shorten a cross gap. -/
theorem clear_between {S : Set (Fin T.k)} {t : ℝ} (hi : i ∈ S) (hj : j ∉ S)
    (hm : ∀ a ∈ S, ∀ b ∉ S, ∀ d f : Fin 3 → ℤ,
      t ≤ ‖T.ctr a d - T.ctr b f‖ - (T.radius a + T.radius b))
    (hp : p ∈ T.MPos) (ha : p ∈ T.onO (i,0)) (hb : T.IsCol p j e t)
    (s : ℝ) (hs : 0 < s) (hst : s < t) (b : Label T) :
    T.radius b.1 < ‖p.1 + s • p.2 - T.ctr b.1 b.2‖ := by
  let q := p.1 + s • p.2
  let r := p.1 + t • p.2
  have h₀ : dist p.1 (T.ctr i 0) = T.radius i := by rw [dist_eq_norm];exact ha
  have h₁ : dist r (T.ctr j e) = T.radius j := by rw [dist_eq_norm];exact hb.2.1
  have h₂ : dist q p.1 = s := by
    rw [dist_eq_norm]
    unfold q
    rw [add_sub_cancel_left,norm_smul,hp.1,mul_one,Real.norm_eq_abs,abs_of_pos hs]
  have h₃ : dist q r = t-s := by
    rw [dist_comm,dist_eq_norm]
    unfold q r
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hp.1,mul_one,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hst)]
  change T.radius b.1 < ‖q - T.ctr b.1 b.2‖
  rw [← dist_eq_norm]
  by_cases h : b.1 ∈ S
  · have hu := hm _ h _ hj b.2 e
    rw [← dist_eq_norm] at hu
    linarith [dist_triangle_left (T.ctr b.1 b.2) (T.ctr j e) q,
      dist_triangle q r (T.ctr j e)]
  have hu := hm _ hi _ h 0 b.2
  rw [← dist_eq_norm] at hu
  linarith [dist_triangle_left (T.ctr i 0) (T.ctr b.1 b.2) q,
    dist_triangle q p.1 (T.ctr i 0)]

end Flows.Billiards3D.Section.Polygon.Visibility
