import Flows.Billiards3D.Endpoints.EndJump

/-! # The point source operator on a finite segment -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {a : ℕ → Orbit T} {p : States} {i : ℤ} {m : ℕ}

namespace FiniteSource

/-- The point source at index i−m−1.
Before and after refer to the reflection at index i. -/
def before (z : Word T) (p : States) (i : ℤ) : ℕ → Op
  | 0 => (flight p (i-1))⁻¹ • (1 : Op)
  | m+1 => advance (flight p (i-1)) (turn z p (i-1) (before z p (i-1) m))

/-- After. -/
def after (z : Word T) (p : States) (i : ℤ) (m : ℕ) := turn z p i (before z p i m)
end FiniteSource

namespace Approx

/-- The incoming point source is a finite limit. -/
theorem before (h : Approx a z n p) (hl : -(n:ℤ) ≤ i-m-1) (hr : i ≤ n) :
    Tendsto (fun j => K (a j) i m) atTop (𝓝 (FiniteSource.before z p i m)) := by
  induction m generalizing i with
  | zero =>
    have ht : Leg (some n) (i-1) := ⟨inside_iff.mpr ⟨by omega,by omega⟩,
      inside_iff.mpr ⟨by omega,by omega⟩⟩
    simp only [K,FiniteSource.before]
    exact ((h.flight ht).inv₀ (h.flight_pos ht).ne').smul tendsto_const_nhds
  | succ m ih =>
    have ht : Leg (some n) (i-1) := ⟨inside_iff.mpr ⟨by omega,by omega⟩,
      inside_iff.mpr ⟨by omega,by omega⟩⟩
    simp only [K,FiniteSource.before]
    have he : i-1 ≤ n := by omega
    have hl' : -(n:ℤ) ≤ i-1-m-1 := by omega
    exact advance_limit (h.turn ht.1 (ih (i := i-1) hl' he))
      (fun j => out_form (a j) (i-1) m) (h.flight ht) (h.flight_pos ht)

/-- After. -/
theorem after (h : Approx a z n p) (hl : -(n:ℤ) ≤ i-m-1) (hr : i ≤ n) :
    Tendsto (fun j => out (a j) i m) atTop (𝓝 (FiniteSource.after z p i m)) :=
  h.turn (inside_iff.mpr ⟨by omega,hr⟩) (h.before hl hr)

/-- The determinant on the moving transverse plane. -/
theorem det_limit {F : ℕ → Op} {A : Op} {u : ℕ → E3}
    (hf : Tendsto F atTop (𝓝 A)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => LinearMap.det (expand (u j) (u j) (F j)).toLinearMap) atTop (𝓝 (LinearMap.det (expand v v A).toLinearMap)) := by
  have ht := (rank_cont.tendsto v).comp hu
  have he : Tendsto (fun j => expand (u j) (u j) (F j)) atTop (𝓝 (expand v v A)) :=
    (hf.mul ((tendsto_const_nhds (x := (1:Op))).sub ht)).add ht
  exact (ContinuousLinearMap.continuous_det.tendsto _).comp he

end Approx

namespace FiniteSource

/-- The product of transverse determinants.
The parameter m counts interior collisions between the two
endpoints at i and i+m+1. -/
def factor (z : Word T) (p : States) (i : ℤ) (m : ℕ) :=
  LinearMap.det (expand (p i).2 (p i).2 (1 + flight p i • after z p i m)).toLinearMap

/-- Jacobian. -/
def jacobian (z : Word T) (p : States) (i : ℤ) (m : ℕ) :=
  flight p i ^ 2 * ∏ k ∈ Finset.range m, factor z p (i+k+1) k
end FiniteSource

namespace Approx

/-- Convergence of the finite product. -/
theorem jacobian (h : Approx a z n p) (hl : -(n:ℤ) ≤ i) (hr : i+m+1 ≤ n) :
    Tendsto (fun j => jac (a j) i m) atTop (𝓝 (FiniteSource.jacobian z p i m)) := by
  have h₀ : Leg (some n) i := ⟨inside_iff.mpr ⟨hl,by omega⟩,inside_iff.mpr ⟨by omega,by omega⟩⟩
  have hf (k) (hk : k ∈ Finset.range m) :
      Tendsto (fun j => stretch (a j) (i+k+1) k) atTop
        (𝓝 (FiniteSource.factor z p (i+k+1) k)) := by
    have := Finset.mem_range.mp hk
    have ht : Leg (some n) (i+k+1) :=
      ⟨inside_iff.mpr ⟨by omega,by omega⟩,inside_iff.mpr ⟨by omega,by omega⟩⟩
    have hc := h.after (i := i+k+1) (m := k) (by omega) (by omega)
    simp only [(stretch_bound _ _ _).1]
    exact det_limit ((tendsto_const_nhds (x := (1:Op))).add ((h.flight ht).smul hc))
      ((h.state _ ht.1).snd_nhds)
  simp only [jac_prod,FiniteSource.jacobian]
  exact ((h.flight h₀).pow 2).mul (tendsto_finsetProd _ hf)

end Approx

end Flows.Billiards3D.Section.Polygon
