import Flows.Billiards3D.Tiles.TileBoundary
import Flows.Billiards3D.Tiles.JoinRetainedGrid

/-! # TileChooseFamily -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}
variable {κ C w : ℝ} {H : A.I × A.J → ℝ}

/-- Choose both readings and the affine map
once for each selected cell of the coded block. -/
theorem choose_family [BorelSpace M] {z : Orbit T} {β L lam : ℝ} {n₀ N : ℕ}
    (a : Coded S z β n₀ N L lam) {Q : a.block.I × a.block.J → ℝ}
    (hk : 1 ≤ K) (hU : a.block.Q ⊆ U.domain)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) (hκ : 0 < κ)
    (hd : 2*K*e^(1+κ) ≤ b/4)
    (h : ∀ i ∈ F, (∃ x ∈ a.block.Q, U.coord x ∈ cell e i) ∧
      a.block.SmallCube Q U κ e (base e i)) :
    ∃ P : Family a.block U F e b (2*K*e^(1+κ)), ∀ j : F,
      a.block.AtPatch U (base e j) κ e (P.affine j) (P.X j) (P.Y j) := by
  have hp (j : F) : (a.block.patch U (base e j) e).Nonempty := by
    obtain ⟨x,hx,hi⟩ := (h j j.property).1
    let v := a.block.chart.symm ⟨x,hx⟩
    have hv : a.block.point v = x := congrArg Subtype.val (a.block.chart.apply_symm_apply _)
    refine ⟨v,?_⟩
    change U.coord (a.block.point v) ∈ cube (base e j) e
    rw [hv]
    exact cell_subset e j hi
  choose f X Y hh using fun j : F =>
    a.at_patch hk hU he he' hκ (hp j) (h j j.property).2
  exact ⟨⟨f,X,Y,hk,he,hb,hd,hU,fun j x hx y hy => ((hh j).coordinates x hx y hy).2⟩,hh⟩

end Flows.Billiards3D.Section.Tiles
