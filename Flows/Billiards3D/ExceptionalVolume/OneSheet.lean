import Flows.Billiards3D.FluxCharts.ChartPrefix
import Flows.Billiards3D.ExceptionalVolume.SheetBand
import Flows.Billiards3D.ExceptionalVolume.SheetVolume
/-! # The one-sheet bound with the prefix chosen before the cutoff -/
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

def OneSheet (T : Table) (m : Fin T.k) (e D c α K ε : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {F G : Frame} {V : Set (Y)}, Region T m F G e n₀ V →
    ∀ N : ℕ, ∀ {a : ℕ → Orbit T} {x : Positions} {z : Word T} {j : ℕ} {b : Label T}
      {y : Y} {r : Bool} {d : Fin 3 → ℤ},
    Converges a x z → UniquePhysical T x j b → y ∈ V →
    state x 0 = incident (T:=T) (m,d) F G r y →
    state (fun l => x (-l)) 0 = incident (T:=T) (m,d) F G (!r) y →
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 y, ∀ W : Set (Y), Shape V D c p.1 W → p.2 ∈ W →
      (T.muFlat (offset T)).real (box T m F G W ∩ earlyBad T α (K*p.1) N) < ε * (T.muFlat (offset T)).real (box T m F G W)

theorem one_sheet_at (hT : T.FiniteHorizon) (m : Fin T.k)
    (he : 0 < e) (hD : 0 < D) (hc : 0 < c) (ha : 0 < α) (hk : 0 < K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, OneSheet T m e D c α K ε n₀ := by
  obtain ⟨β,hb,hβ⟩ := axis_bound_exists hT
  obtain ⟨n₀,hn⟩ := volume_prefix hT m he hD hc hb ha hk hε
  refine ⟨n₀,?_⟩
  intro F G V hv N a x z j b y r d hx hm hy h₁ h₂
  have hp := incident_valid (he.trans_le (hv.incidence y hy)) (hv.regular y hy) d r
  have hp' := incident_valid (he.trans_le (hv.incidence y hy)) (hv.regular y hy) d (!r)
  rw [← h₁] at hp
  rw [← h₂] at hp'
  have hnorm : ‖y.2‖ ≤ 1 := by simpa [disk] using (hv.bounded hy).2
  obtain ⟨H,q,δ,hδ,hs⟩ := early_band hT ha hβ hx hm hnorm h₁ h₂ hp.1 hp'.1 hp.2 N
  obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp hs
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ K*h < δ ∧ 3*(D*h) < ρ/2 := by
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h₃ := ht.const_mul K
    have h₄ := (ht.const_mul D).const_mul 3
    simp only [mul_zero] at h₃ h₄
    exact (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
      ((h₃.eventually (gt_mem_nhds hδ)).and (h₄.eventually (gt_mem_nhds (half_pos hρ))))
  have hu0 : ∀ᶠ u in 𝓝 y, u ∈ ball y (ρ/2) := ball_mem_nhds y (half_pos hρ)
  refine (hsmall.prod_mk hu0).mono ?_
  rintro ⟨h,u⟩ ⟨⟨hh,hk',hd⟩,hu⟩ W hw hw'
  have aux (v : Y) (hv : v ∈ ball u (3*(D*h))) := hr (y := v)
    ((dist_triangle v u y).trans_lt (by
      have h₁ := (mem_ball.mp hv).trans hd
      have h₂ := mem_ball.mp hu
      linarith only [h₁,h₂]))
  refine hn F G N h hh W u H q hw.measurable (hw.inside.trans hv.bounded)
    (fun v h => hv.incidence v (hw.inside h)) hw.lower (hw.size u hw')
    (fun v hv => (aux v hv).1) ?_
  intro v hv' w hwv hg
  have hdist : v ∈ ball u (3*(D*h)) :=
    ball_subset_ball (by nlinarith : D*h ≤ 3*(D*h)) (hw.size u hw' hv')
  exact (aux v hdist).2 w hwv _ (mul_pos hk hh) hk' hg

end Flows.Billiards3D.Section.Polygon
end
