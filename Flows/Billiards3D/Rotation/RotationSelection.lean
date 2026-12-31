import Flows.Billiards3D.Rotation.RotationSelect

/-! # Uniform choice of the small chart radius for the rotation construction -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

/-- For Lemma 22.5. The reduction holds for all sufficiently small radii. -/
theorem reductions (T : Table) (P₀ : Params) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → T.Adm P →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ Reduction T P A B := by
  obtain ⟨w,θ,C,hθ,hC,hs⟩ := short_steps T P₀.toTableConst P₀.a_pos
  obtain ⟨d,hd,h⟩ := hs P₀ rfl rfl
  have ht := (Real.continuous_sqrt.tendsto 0).const_mul (P₀.Cτ P₀.b)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually_le_const (show P₀.Cτ P₀.b * √0 < P₀.sf/8 by
      rw [Real.sqrt_zero,mul_zero]; exact div_pos P₀.sf_pos (by norm_num)))
  refine ⟨min d (r/2),by positivity,fun P hp hd' ha => ?_⟩
  have hδ := P.δ_pos
  refine reduction ha hθ.2.le (mul_nonneg hC (by positivity))
    (h P hp (le_min_iff.mp hd').1 ha) ?_
  rw [hp.1,hp.2.2.1]
  exact he (by rw [Real.dist_eq,sub_zero,abs_of_pos hδ]; linarith [(le_min_iff.mp hd').2])

/-- The same reduction preserves the curvature bound. -/
theorem Reduction.regular {T : Table} {P : Params} {A B L : ℝ}
    (hg : Reduction T P A B) (ha : T.Adm P) (hl : 0 ≤ L)
    (hb : P.νs P.a * L + T.Ccurv P.toTableConst P.b ≤ L)
    (ℓ : StdPair) (h : Starts T P ℓ) (hc : Lip L ℓ) :
    ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧
      (∀ j, Recent T P (H.pair j) ∧ Lip L (H.pair j)) ∧ Spread T ℓ H s ∧
      (∀ j, s j ∈ Icc 0 A ∧ Move T P ℓ (H.pair j) (P.M+2) (s j) 1) ∧
      H.bdry ≤ ENNReal.ofReal (B*(1+ℓ.bdry)) := by
  obtain ⟨H,s,hH,hp,hs,hm,he⟩ := hg ℓ h
  exact ⟨H,s,hH,fun j => ⟨hp j,lip_invariant ha hl hb (hm j).2.descent
    (hp j).heir.std.isGen hc⟩,hs,hm,he⟩

end Flows.Billiards3D.Front.Rotation
