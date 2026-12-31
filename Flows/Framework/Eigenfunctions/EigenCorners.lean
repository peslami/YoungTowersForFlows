module

public import Flows.Framework.Eigenfunctions.EigenBackward
public import Flows.Framework.Displacement.Displacement
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The eigenfunction phase at four corners -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {b : ℝ} {W : X → ℂ} {U : (ℕ → ι) → ℂ}
    {x z : X} {y v : ℕ → ι}

/-- Exclusion of a short nonzero period.
Taking norms in the complex exponential identity gives an
integer multiple of the full period. -/
theorem eigen_small_phase {t : ℝ} (hb : b ≠ 0) (ht : 0 < |t|)
    (hs : |b| * |t| < 2 * Real.pi) :
    Complex.exp (↑(b * t) * Complex.I) ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg norm hn
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    Complex.norm_intCast,Complex.norm_ofNat,abs_of_pos Real.pi_pos] at hi
  have hn' : n ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,abs_zero,zero_mul] at hi
    exact (mul_pos (abs_pos.mpr hb) ht).ne' hi
  have h₁ : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn'
  rw [hi] at hs
  exact hs.not_ge (le_mul_of_one_le_left (by positivity) h₁)

/-- Comparison of two pasts at a fixed future.
Subtract the shifts at the two pasts to eliminate the
coefficient at the stable origin. -/
theorem eigen_two_pasts
    (hy : V.correctedEigen b W (x,y) = U y)
    (hv : V.correctedEigen b W (x,v) = U v) :
    Complex.exp (↑(b * (T.B.shift x (V.π v) - T.B.shift x (V.π y))) * Complex.I) *
      U v = U y := by
  rw [← hv,← hy,correctedEigen,correctedEigen,← mul_assoc,← Complex.exp_add,
    ← add_mul,← Complex.ofReal_add]
  dsimp only
  congr 4
  ring

/-- Phase of the temporal displacement.
At either future the phase carries the same nonzero past
coefficient to the other one. Their quotient is one. -/
theorem eigen_corners (hx : W x ≠ 0)
    (hxy : V.correctedEigen b W (x,y) = U y)
    (hzy : V.correctedEigen b W (z,y) = U y)
    (hxv : V.correctedEigen b W (x,v) = U v)
    (hzv : V.correctedEigen b W (z,v) = U v) :
    Complex.exp (↑(b * displacement T.B.shift x z (V.π y) (V.π v)) * Complex.I) = 1 := by
  have hv : U v ≠ 0 := by
    rw [← hxv,correctedEigen]
    exact mul_ne_zero (Complex.exp_ne_zero _) hx
  have he := mul_right_cancel₀ hv
    ((V.eigen_two_pasts hzy hzv).trans (V.eigen_two_pasts hxy hxv).symm)
  rw [displacement,show T.B.shift z (V.π v) - T.B.shift x (V.π v) -
      T.B.shift z (V.π y) + T.B.shift x (V.π y) =
    (T.B.shift z (V.π v) - T.B.shift z (V.π y)) -
    (T.B.shift x (V.π v) - T.B.shift x (V.π y)) by ring,
    mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)]

/-- Four corners at nonzero frequency.
A nonzero displacement shorter than one period prevents the
four coefficient equations from holding together. -/
theorem eigen_corners_false (hb : b ≠ 0) (hx : W x ≠ 0)
    (hxy : V.correctedEigen b W (x,y) = U y)
    (hzy : V.correctedEigen b W (z,y) = U y)
    (hxv : V.correctedEigen b W (x,v) = U v)
    (hzv : V.correctedEigen b W (z,v) = U v)
    (hl : 0 < |displacement T.B.shift x z (V.π y) (V.π v)|)
    (hu : |b| * |displacement T.B.shift x z (V.π y) (V.π v)| < 2 * Real.pi) :
    False :=
  eigen_small_phase hb hl hu (V.eigen_corners hx hxy hzy hxv hzv)

end
end Flows.Framework.YoungStructure.Realization
