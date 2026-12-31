import Flows.Billiards3D.Fronts.FrontGeometry

/-! # Uniform estimates for cut fronts -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {A B K L : ℝ}

/-- Uniform control through the previous collision.
The four differences are estimated together in the position distance
on the actual front, with no lower bound on the collision cosine. -/
theorem previous_bounds (ha : T.Adm P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ, T.IsPair P ℓ → ∀ u ∈ ℓ.D, ∀ v ∈ ℓ.D,
      let x := T.xf P.sf ℓ.toStdGraph u
      let y := T.xf P.sf ℓ.toStdGraph v
      let z := previous P x
      let w := previous P y
      ‖x-y‖ + ‖z.1-w.1‖ + ‖T.nrm z.1 - T.nrm w.1‖ +
        |⟪z.2,T.nrm z.1⟫ - ⟪w.2,T.nrm w.1⟫| ≤ C*‖ℓ.pos u - ℓ.pos v‖ := by
  obtain ⟨L,hL⟩ := charts ha
  have hl := zero_lt_one.trans_le hL.one
  have hs := P.sf_pos
  have hn : 0 < normalCost T P := (inv_pos.mpr T.rmin_pos).trans_le (le_max_left _ _)
  let D := 2 + (1+2*normalCost T P)*(1+P.sf)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D*L,by positivity,?_⟩
  intro ℓ h u hu v hv x y z w
  have hx := (previous_mem ha h hu).1
  have hy := (previous_mem ha h hv).1
  have hv' : ‖z.2-w.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
  have hf : ‖x-y‖ ≤ L * ‖ℓ.pos u - ℓ.pos v‖ := (hL.bounds ℓ h _ hu _ hv).2.2.trans
    (mul_le_mul_of_nonneg_left (ℓ.norm_sub_le_norm_pos_sub v u) hl.le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hd.le)
  have hc := cosine_lip (x:=z) (y:=w) hx hy
  have hb := normal_lip ha (x:=z) (y:=w) hx hy
  have hp : ‖z.1-w.1‖ ≤ (1+P.sf)*‖x-y‖ := previous_lip P x y
  unfold D
  linarith only [hv',hc,hb,hp,mul_le_mul_of_nonneg_left hp hn.le]

/-- For Lemma 22.3. Growth at collisions with invariant curvature.
The weighted boundary is a sum over the descendant labels. Inverse
transport uses the physical clock on each label. -/
theorem Growth.regular (hg : Growth T P A B K) (ha : T.Adm P) (hl : 0 ≤ L)
    (hb : P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L)
    (ℓ : StdPair) (h : Starts T P ℓ) (hc : Lip L ℓ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧
      (∀ j, T.IsPair P (H.pair j) ∧ Lip L (H.pair j)) ∧ Spread T ℓ H s ∧
      (∀ j, s j ∈ Icc 0 (A*(n+1 : ℝ)) ∧ Move T P ℓ (H.pair j) n (s j) (K*P.νs P.a^n)) ∧
      H.bdry ≤ ENNReal.ofReal (B*(1+ℓ.bdry)) := by
  obtain ⟨H,s,hH,hp,hs,hm,he⟩ := hg ℓ h n hn
  exact ⟨H,s,hH,fun j => ⟨hp j,lip_invariant ha hl hb (hm j).2.descent
    (hp j).std.isGen hc⟩,hs,hm,he⟩

/-- Choice of an invariant curvature bound.
The new bound includes the initial bound and is preserved by every cut. -/
theorem invariant_bound (T : Table) (P : Params) (L₀ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L₀ ≤ L ∧ P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L := by
  have h := sub_pos.mpr (P.νs_lt_one P.a_pos)
  let L := max 1 (max L₀ (T.Ccurv P.toTableConst P.b / (1-P.νs P.a)))
  have hb : L₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hc : T.Ccurv P.toTableConst P.b / (1-P.νs P.a) ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨L,zero_lt_one.trans_le (le_max_left _ _),hb,by linarith only [(div_le_iff₀ h).mp hc]⟩

end Flows.Billiards3D.Front
