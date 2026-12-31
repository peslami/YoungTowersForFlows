import Flows.Billiards3D.Tiles.TileBoundaryPower

/-! # TileLossBound -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)
variable {κ a β c q : ℝ}

/-- Apply the uncovered-set bound at the chosen
powers, including both losses in the selection of cells. -/
theorem loss_bound [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {G : Set M} {A₀ B₀ : ℝ} (hK : 0 < K)
    (hl : 0 < l) (hl' : l ≠ ∞) (hr : r ≠ ∞)
    (hn : (flat S).real univ = 1)
    (hs : 2*(5*K*b) ≤ e)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G)
    (hc : (flat S).real (A.Q \ ⋃ j : F, onSection U (cell e j)) ≤
      A₀*q^(a/4)+B₀*q^(a/4-9*β))
    (hd : A₀*q^(a/4)+B₀*q^(a/4-9*β)+(8*r.toReal/l.toReal)*((5*K*b)/e) ≤
      q^(Choice.exponent a β)) :
    (flat S).real (A.Q \ P.union) ≤ q^(Choice.exponent a β) := by
  have hu := (measureReal_mono (μ := flat S)
    (subset_univ (⋃ j : F, onSection U (cell e j)))).trans_eq hn
  have h₁ := P.scale
  have h₂ := P.side_pos
  exact (P.loss hs hl hl' hr hv ht).trans
    ((add_le_add hc (mul_le_of_le_one_right (by positivity) hu)).trans hd)

end Family

end Flows.Billiards3D.Section.Tiles
