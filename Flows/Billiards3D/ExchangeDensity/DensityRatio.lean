import Flows.Billiards3D.Exchange.FiniteSwap

/-! # Density comparison for two independent half words

Split at collision zero. The histories used for the two incoming
curvatures need not agree across this cut.
-/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature Orbit

variable {T : Table} {w u x : Orbit T} {n : ℕ}

/-- The two closed intervals of agreement come from the switched labels. -/
theorem Swapped.closed_halves (hx : Swapped w u n x) (hc : w.ball 0 = u.ball 0) :
    Agree w x (Icc (-(n:ℤ)) 0) ∧ Agree u x (Icc 0 (n:ℤ)) := by
  constructor
  · apply literal_agreement
    rintro i ⟨hi,hj⟩
    rw [hx.labels i (inside_iff.mpr ⟨hi,by omega⟩),splice_left w u hj]
  apply literal_agreement
  rintro i ⟨hi,hj⟩
  rw [hx.labels i (inside_iff.mpr ⟨by omega,hj⟩),splice_right hc hi]

/-- A uniform bound at the cut for the difference of the two logarithms.
The cost at zero controls the change of the reflection data. The remaining
four terms use only the upper bound on actual point-source curvatures. -/
theorem cut_error (hT : T.FiniteHorizon) (d : Control T) :
    ∃ S : ℝ, 0 < S ∧ ∀ (w x : Orbit T) (m : ℕ), Agree w x {0} →
    |log (separationArea x 0 m m) - log (separationArea w 0 m m)| ≤
      S * (4*d.δ⁻¹ + cost w x 0) := by
  obtain ⟨S,hS,h⟩ := log_separation hT d
  refine ⟨S,hS,fun w x m ha => ?_⟩
  refine (h w x 0 ha m m m m).trans (mul_le_mul_of_nonneg_left ?_ hS.le)
  have hb (v z : Orbit T) (i : ℤ) :
      ‖K v i m - K z i m‖ ≤ d.δ⁻¹ + d.δ⁻¹ :=
    (norm_sub_le _ _).trans (add_le_add (K_upper d v i m) (K_upper d z i m))
  linarith only [hb x w 0,hb x.rev w.rev (-0)]

/-- The half-length is m+1. In particular m=0 gives the shortest bridge. -/
theorem half_density_logs (hT : T.FiniteHorizon) (d : Control T) {B : ℝ} (hB : 0 ≤ B) :
    ∃ L : ℝ, ∀ (m : ℕ) (w u x : Orbit T),
      Agree w x (Icc (-((m+1:ℕ):ℤ)) 0) → Agree u x (Icc 0 ((m+1:ℕ):ℤ)) →
      (∑ j ∈ Finset.range (m+2), cost w x (-((m+1:ℕ):ℤ)+j)) ≤ B →
      (∑ j ∈ Finset.range (m+2), cost u x (j:ℤ)) ≤ B →
      |leftLog x 0 (m+1) m m - leftLog w 0 (m+1) m m| ≤ L ∧
      |rightLog x 0 (m+1) m - rightLog u 0 (m+1) m| ≤ L := by
  obtain ⟨R,b⟩ := bounds d
  obtain ⟨J,hJ,hj⟩ := logj d
  obtain ⟨S,hS,hs⟩ := cut_error hT d
  have hr := zero_le_one.trans b.one
  refine ⟨R*B + J*B + S*(4*d.δ⁻¹+B),?_⟩
  intro m w u x hw hux hl hu
  let l := -((m+1:ℕ):ℤ)
  have hz : l + m + 1 = 0 := by unfold l; omega
  have hp : l + ((m+1:ℕ):ℤ) = 0 := by unfold l; omega
  have hc₁ : cost w x l ≤ B := by
    simpa only [Nat.cast_zero,add_zero] using
      (cost_summand w x l (m := m) (j := 0) (by omega)).trans hl
  have hc₂ : cost w x 0 ≤ B := by
    simpa only [hp] using (cost_summand w x l (m := m) (j := m+1) le_rfl).trans hl
  have hc₃ : cost u x (m+1:ℕ) ≤ B :=
    (Finset.single_le_sum (f := fun j : ℕ => cost u x (j:ℤ))
      (fun _ _ => cost_nonneg _ _ _) (Finset.mem_range.mpr (by omega : m+1 < m+2))).trans hu
  have hcl := (log_cosine b hw (show l ∈ Icc (-((m+1:ℕ):ℤ)) 0 from
    ⟨le_rfl, by unfold l; omega⟩)).trans (mul_le_mul_of_nonneg_left hc₁ hr)
  have hcr := (log_cosine b hux (show ((m+1:ℕ):ℤ) ∈ Icc 0 ((m+1:ℕ):ℤ) from
    ⟨by omega, le_rfl⟩)).trans (mul_le_mul_of_nonneg_left hc₃ hr)
  have hjl := (hj w x l m (by rw [hz]; exact hw)).trans
    (mul_le_mul_of_nonneg_left hl hJ.le)
  have hu' : (∑ j ∈ Finset.range (m+2), cost u x (0+j)) ≤ B := by
    simpa only [zero_add] using hu
  have hjr := (hj u x 0 m (by simpa only [zero_add,Nat.cast_add,Nat.cast_one] using hux)).trans
    (mul_le_mul_of_nonneg_left hu' hJ.le)
  have hsep := (hs w x m (hw.mono (singleton_subset_iff.mpr
    (by simp)))).trans (mul_le_mul_of_nonneg_left (add_le_add_right hc₂ _) hS.le)
  constructor
  · simp only [leftLog,Nat.cast_zero,mul_zero]
    exact abs_log_diff.trans (add_le_add (add_le_add hcl hjl) hsep)
  simp only [rightLog,Nat.cast_zero,mul_zero]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hcr hjr).trans
    (le_add_of_nonneg_right (by have := d.gap.1; positivity)))

/-- The multiplicative bound is uniform over the depth and the supplying
words whenever the four closed half-word cost sums have a common bound. -/
theorem finite_density_ratio_of_words (hT : T.FiniteHorizon) (d : Control T) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ w u x y : Orbit T,
    EqOn x.ball w.ball (Icc (-(n:ℤ)) 0) → EqOn x.ball u.ball (Icc 0 (n:ℤ)) →
    EqOn y.ball u.ball (Icc (-(n:ℤ)) 0) → EqOn y.ball w.ball (Icc 0 (n:ℤ)) →
    (∑ j ∈ Finset.range (n+1), cost w x (-(n:ℤ)+j)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost u x (j:ℤ)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost u y (-(n:ℤ)+j)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost w y (j:ℤ)) ≤ B →
    endDensity w n * endDensity u n ≤ C * (endDensity x n * endDensity y n) := by
  obtain ⟨L,h⟩ := half_density_logs hT d hB
  refine ⟨exp (4*L),exp_pos _,?_⟩
  rintro (_|m) hn
  · omega
  intro w u x y hxw hxu hyu hyw h₁ h₂ h₃ h₄
  obtain ⟨hl,hr⟩ := h m w u x
    (literal_agreement (fun _ hi => (hxw hi).symm))
    (literal_agreement (fun _ hi => (hxu hi).symm)) h₁ h₂
  obtain ⟨hl',hr'⟩ := h m u w y
    (literal_agreement (fun _ hi => (hyu hi).symm))
    (literal_agreement (fun _ hi => (hyw hi).symm)) h₃ h₄
  have hsplit (v : Orbit T) := endDensity_split hT d v (n := m+1) (k := 0)
    (m := m) (q := m) (by omega) (by omega)
  have hb (v z : Orbit T) := mul_pos (endDensity_pos v (m+1)) (endDensity_pos z (m+1))
  rw [← Real.log_le_log_iff (hb w u) (mul_pos (exp_pos _) (hb x y)),
    Real.log_mul (exp_pos _).ne' (hb x y).ne',log_exp,
    Real.log_mul (endDensity_pos w _).ne' (endDensity_pos u _).ne',
    Real.log_mul (endDensity_pos x _).ne' (endDensity_pos y _).ne',
    hsplit w, hsplit u, hsplit x, hsplit y]
  linarith only [(abs_le.mp hl).1,(abs_le.mp hr).1,(abs_le.mp hl').1,(abs_le.mp hr').1]

/-- The exact switched-word version used on the endpoint integral. -/
theorem finite_density_ratio (hT : T.FiniteHorizon) (d : Control T) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ w u x y : Orbit T,
    w.ball 0 = u.ball 0 → Swapped w u n x → Swapped u w n y →
    (∑ j ∈ Finset.range (n+1), cost w x (-(n:ℤ)+j)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost u x (j:ℤ)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost u y (-(n:ℤ)+j)) ≤ B →
    (∑ j ∈ Finset.range (n+1), cost w y (j:ℤ)) ≤ B →
    endDensity w n * endDensity u n ≤ C * (endDensity x n * endDensity y n) := by
  obtain ⟨C,hC,h⟩ := finite_density_ratio_of_words hT d hB
  refine ⟨C,hC,fun n hn w u x y hc hx hy => h n hn w u x y ?_ ?_ ?_ ?_⟩
  · rintro i ⟨hi,hj⟩
    rw [hx.labels i (inside_iff.mpr ⟨hi,by omega⟩),splice_left w u hj]
  · rintro i ⟨hi,hj⟩
    rw [hx.labels i (inside_iff.mpr ⟨by omega,hj⟩),splice_right hc hi]
  · rintro i ⟨hi,hj⟩
    rw [hy.labels i (inside_iff.mpr ⟨hi,by omega⟩),splice_left u w hj]
  · rintro i ⟨hi,hj⟩
    rw [hy.labels i (inside_iff.mpr ⟨by omega,hj⟩),splice_right hc.symm hi]

end Flows.Billiards3D.Section.Polygon
end
