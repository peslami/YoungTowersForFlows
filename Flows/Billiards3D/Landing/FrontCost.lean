import Flows.Billiards3D.Landing.FrontSeries

/-! # Uniform estimate over all descendants -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {ℓ : StdPair} {G : Coll} {s : G.ι → ℝ}

variable {P : Params} {h : T.FiniteHorizon} {n : ℕ} {K t L : ℝ}
    {f : E3 × E3 → ℝ} {g : Phase T → ℝ}

/-- Weighted cost at a fixed time.
Only the weighted sum of the boundary functionals enters this estimate. -/
theorem Spread.bound (hw : Spread T ℓ G s) (ha : T.Adm P) (hs : Starts T P ℓ)
    (hg : P.IsGenFamily G) (hp : ∀ i, T.IsPair P (G.pair i))
    (hm : ∀ i, Move T P ℓ (G.pair i) n (s i) K)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ 1)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : G.bdry ≤ ENNReal.ofReal (B*(1+ℓ.bdry)))
    (ht : ∀ i, TestBound h (G.pair i).meas (observeAt h (t-s i))
      (fun x => f (act T (-s i) x)) (C*(1+(G.pair i).bdry))) :
    TestBound h ℓ.meas (observeAt h t) f (C*(1+B)*(1+ℓ.bdry)) := by
  intro L g hu
  have hR := hs.pre.std.toIsGenStdPair.bdry_nonneg
  have hl := zero_le_one.trans hu.constant
  obtain ⟨b,he,hb'⟩ := family_cost hg (by positivity) hb
  have hm' := hw.center ha hs hp hm hf hu t
  rw [← Real.norm_eq_abs]
  refine (hm'.norm_le_of_bounded (hb'.mul_right (C*L)) ?_).trans ?_
  · intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (G.p_pos i)]
    exact (mul_le_mul_of_nonneg_left (ht i L g hu) (G.p_pos i).le).trans_eq (by ring)
  have hx : b ≤ (1+B)*(1+ℓ.bdry) := by linarith
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ C*L)).trans_eq (by ring)

end Flows.Billiards3D.Front
