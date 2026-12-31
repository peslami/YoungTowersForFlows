import Flows.Billiards3D.Transport.TransportVector
import Flows.Billiards3D.Transport.WeakCut

/-! # Regular charts indexed by a finite collision history -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

/-- A chart with fixed lifted obstacles.
Only the open cover and estimates are used. The chart boundaries
do not serve as boundaries for integration by parts. -/
structure Block (D : Disk) (U : Bounds) (L l : ℝ) (k : ℕ) (ψ : E2 → E2)
    (V : Set E2) : Prop where
  domain : IsOpen V
  chart : ∀ x ∈ V, D.At U l k ψ x
  retained : ∀ x ∈ V, (ψ x,l) ∈ D.live (k+1)
  obstacles : ∀ i ≤ k, ∃ j z, ∀ x ∈ V, D.T.IsCol (D.pos i (ψ x,l)) j z
    (D.T.tau1 (D.pos i (ψ x,l)))
  variation : ∀ i ≤ k, ∀ y ∈ V, ∀ z ∈ V,
    ‖D.pos i (ψ y,l)-D.pos i (ψ z,l)‖ ≤ L*(D.P.νs D.P.a^(k-i)*‖y-z‖) ∧
    ‖D.K i (ψ y,l)-D.K i (ψ z,l)‖ ≤ L*(D.P.νs D.P.a^(k-i)*‖y-z‖)

/-- The intermediate states supply a regular impact. -/
theorem Block.impact (h : D.Block U L l k ψ V) (hr : D.Ready U)
    (hl : l ∈ Ioo (0:ℝ) 1) (hL : L ≤ R) (hp : 0 ≤ L) (i : ℕ) (hi : i < k) :
    Chart.Impact U.T U.Q V R (U.P.νs U.P.a^(k-1-i)) (fun x => D.N i (ψ x,l)) := by
  obtain ⟨j,z,hz⟩ := h.obstacles i hi.le
  rw [← hr.table,← hr.params]
  refine ⟨j,D.T.ctr j z,fun x => D.pos i (ψ x,l),fun x => D.K i (ψ x,l),
    fun x => D.pos (i+1) (ψ x,l),fun x hx => ?_,fun x hx y hy => ?_⟩
  · have ha := h.retained x hx
    have hc : (ψ x,l) ∈ D.live i := retained_mono (by omega) ha
    obtain ⟨hb,hn,hs,h₀,hK⟩ := cone_data (hr.cone ha.1 hl (subset_closure hc))
    obtain ⟨he,hm⟩ := hr.exit ha.1 hl (hz x hx)
    exact ⟨hit (hz x hx),(hr.omega ha.1 hl i).1.2.1,(hz x hx).inner_normal_neg,
      hr.flight ha.1 hl i,hb,hn,hs,h₀,fun v hv => (hK v hv).1,he,hm⟩
  have hν := D.P.νs_pos D.P.a_pos
  have ht := D.P.νs_lt_one D.P.a_pos
  have hb (n : ℕ) (hn : n ≤ k) (hn' : n ≤ i+1) :
      L*(D.P.νs D.P.a^(k-n)*‖x-y‖) ≤ R*(D.P.νs D.P.a^(k-1-i)*‖x-y‖) :=
    mul_le_mul hL (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hν.le ht.le (by omega)) (norm_nonneg _)) (by positivity) (hp.trans hL)
  obtain ⟨h₁,h₂⟩ := h.variation i hi.le x hx y hy
  exact ⟨(h.variation (i+1) hi x hx y hy).1.trans (hb _ hi le_rfl),
    h₁.trans (hb _ hi.le (Nat.le_succ _)),h₂.trans (hb _ hi.le (Nat.le_succ _))⟩

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
