import Flows.Billiards3D.FluxCharts.SheetCore
import Flows.Billiards3D.Tangencies.Prefix
import Flows.Billiards3D.FluxCharts.ChartFluxBounds

/-! # Early rejections on the common incident branch -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

open ChartFlux Metric
local notation "Y" => Plane × Plane
variable {F G : Frame} {y : Y} {r : Bool} {j N n₀ : ℕ} {K β : ℝ}

variable {m : Fin T.k} {V W : Set (Y)} {h ε M : ℝ} {d : Fin 3 → ℤ}

structure Region (T : Table) (m : Fin T.k) (F G : Frame) (e : ℝ) (n₀ : ℕ)
    (V : Set (Y)) : Prop where
  compact : IsCompact V
  bounded : V ⊆ disk ×ˢ disk
  incidence : ∀ u ∈ V, e ≤ ⟪cap G u.2,cap F u.1⟫
  regular : ∀ u ∈ V, ∀ r : Bool, RegularPrefix T (incident (T:=T) (m,0) F G r u) n₀

/-- The shape is controlled by its diameter and four-dimensional volume. -/
structure Shape (V : Set (Y)) (D c h : ℝ) (W : Set (Y)) : Prop where
  measurable : MeasurableSet W
  inside : W ⊆ V
  lower : c*h^4 ≤ volume.real W
  size : ∀ u ∈ W, W ⊆ ball u (D*h)

theorem early_witness (hT : T.FiniteHorizon) (w : Orbit T)
    (hw : w.atSection 0 ∈ earlyBad T α k N) :
    ∃ l : ℕ, l ≤ N ∧ ∃ r : Bool, ¬ Margins (orient w r) l (k*scale α l) := by
  obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp hw
  refine ⟨l,Nat.le_of_lt_succ (Finset.mem_range.mp hl),?_⟩
  simp only [failsAt,mem_union,mem_preimage,read_on_orbit hT,atSection_bad hT,shift_margins] at h
  exact h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem early_band (hT : T.FiniteHorizon) (ha : 0 < α) (hβ : axisBound T β)
    (hx : Converges a x z) (hm : UniquePhysical T x j b) (hy : ‖y.2‖ ≤ 1)
    (hy₁ : state x 0 = incident (T:=T) (m,d) F G r y)
    (hy₂ : state (fun l => x (-l)) 0 = incident (T:=T) (m,d) F G (!r) y)
    (hp : state x 0 ∈ T.MPos) (hp' : state (fun l => x (-l)) 0 ∈ T.MPos)
    (hr : RegularPrefix T (state x 0) n₀) (N : ℕ) :
    ∃ (H : Y → ℝ) (q : Fin 2) (δ : ℝ), 0 < δ ∧
      ∀ᶠ u in 𝓝 y, (DifferentiableAt ℝ H u ∧ β ≤ |fderiv ℝ H u (axis q)|) ∧
        ∀ w : Orbit T, w.col 0 = coordAt (T:=T) (m,0) F G u →
          ∀ k : ℝ, 0 < k → k < δ → w.atSection 0 ∈ earlyBad T α k N →
          |H u| ≤ k*exp (-α*n₀) := by
  have hj : n₀ ≤ j := by
    by_contra! hl
    exact prefix_unmarked hx hr j hl b hm.mark
  obtain ⟨H,q,δ,hδ,h⟩ := local_sheet hT hβ hx hm hy hy₁ hy₂ hp hp' N
  refine ⟨H,q,δ,hδ,?_⟩
  filter_upwards [h] with u hu
  refine ⟨hu.1,?_⟩
  intro w hw k hk hsmall hbad
  obtain ⟨l,hl,r',hg⟩ := early_witness hT w hbad
  have hb := mt (orient_margins w d r' l (k*scale α l)).mp hg
  have hs : scale α l ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  obtain ⟨hjl,hH⟩ := hu.2 (w.translate d) (translate_coord hw d) r' l hl _
    (mul_pos hk (scale_pos _ _)) ((mul_le_of_le_one_right hk.le hs).trans_lt hsmall) hb
  refine hH.le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hk.le)
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hj.trans hjl)) (neg_nonpos.mpr ha.le)

end Flows.Billiards3D.Section.Polygon
end
