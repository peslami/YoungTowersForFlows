import Flows.Billiards3D.GrazingLimits.UniquePhysical
import Flows.Billiards3D.FluxCharts.Lift
import Flows.Billiards3D.FluxCharts.PencilActual
import Flows.Billiards3D.FluxCharts.PencilSlice

/-! # A single signed function controls every sufficiently small rejection -/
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

def axisBound (T : Table) (β : ℝ) :=
  ∀ i : Fin T.k, β ≤ 4 * offset T * T.radius i / 12

theorem axis_bound_exists (hT : T.FiniteHorizon) :
    ∃ β : ℝ, 0 < β ∧ axisBound T β := by
  have h : ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ i : Fin T.k, β ≤ 4 * offset T * T.radius i / 12 := by
    refine eventually_all.mpr fun i => ?_
    have := offset_pos hT
    have := T.radius_pos i
    exact (eventually_le_nhds (by positivity : 0 < 4 * offset T * T.radius i / 12)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨β,hβ,hp⟩ := (h.and (show ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β from self_mem_nhdsWithin)).exists
  exact ⟨β,hp,hβ⟩

def incident (o : Label T) (F G : Frame) (r : Bool) :=
  start F G (T.ctr o.1 o.2) (T.radius o.1) r

theorem incident_cont (o : Label T) (F G : Frame) (r : Bool) :
    Continuous (incident o F G r) :=
  continuous_iff_continuousAt.mpr fun _ => (start_smooth _ _ _ _ _ _).continuousAt

theorem opposite_start {s₀ : ℕ → Y} (ha : Converges a x z)
    (hs : ∀ n, (a n).col 0 = incident o F G r (s₀ n))
    (ht : Tendsto s₀ atTop (𝓝 y))
    (hr : ∀ n, (a n).rev.col 0 = incident o F G (!r) (s₀ n)) :
    state x 0 = incident o F G r y ∧
    state (fun j => x (-j)) 0 = incident o F G (!r) y := by
  exact ⟨tendsto_nhds_unique (ha.state_limit 0)
    ((((incident_cont _ _ _ _).tendsto _).comp ht).congr fun n => (hs n).symm),
    tendsto_nhds_unique (ha.reversed.state_limit 0)
      ((((incident_cont _ _ _ _).tendsto _).comp ht).congr fun n => (hr n).symm)⟩

/-- One common function for both insertion and deletion of the mark. -/
theorem local_sheet (hT : T.FiniteHorizon) (hβ : axisBound T β)
    (hx : Converges a x z) (hm : UniquePhysical T x j b) (hy : ‖y.2‖ ≤ 1)
    (hy₁ : state x 0 = incident o F G r y)
    (hy₂ : state (fun l => x (-l)) 0 = incident o F G (!r) y)
    (hp : state x 0 ∈ T.MPos) (hp' : state (fun l => x (-l)) 0 ∈ T.MPos)
    (N : ℕ) :
    ∃ (H : Y → ℝ) (d : Fin 2) (δ : ℝ), 0 < δ ∧
      ∀ᶠ u in 𝓝 y, (DifferentiableAt ℝ H u ∧ β ≤ |fderiv ℝ H u (axis d)|) ∧
        ∀ w : Orbit T, w.col 0 = coordAt o F G u → ∀ r' : Bool, ∀ l : ℕ, l ≤ N →
        ∀ s : ℝ, 0 < s → s < δ → ¬ Margins (orient w r') l s →
          j ≤ l ∧ |H u| < s := by
  have hmark := hm.mark
  have hn : ∀ k : ℕ, k < j → ∀ c : Label T, ¬ IncomingMark T x k c := by
    intro k hk c h
    have := (hm.forward _ _ h).1
    omega
  obtain ⟨hr,he,hl,hg⟩ := marked hT hx hn hmark
  rw [← he,hy₁] at hl hg
  rw [hy₁] at hr
  unfold incident at hr
  let H := sheet F G (T.ctr o.1 o.2) (T.radius o.1) r (wordPrefix z 0 j)
    (T.ctr b.1 b.2) (T.radius b.1)
  have hH : H y = 0 := hg
  obtain ⟨d,hd⟩ := sheet_axis hy (mul_pos (by norm_num) (offset_pos hT)) hr hl (T.radius_pos _) hH
  obtain ⟨δ,hδ,hf⟩ := sheet_neighborhood hT hx hp N j b
    (fun hy h₀ => hx.transfer_unique hy h₀ hm)
  obtain ⟨η,hη,hb⟩ := clear_neighborhood hT hx.reversed hp' (N+1)
    (fun l _ => hm.backward l)
  refine ⟨H,d,min δ η,lt_min hδ hη,?_⟩
  rw [hy₁] at hf
  rw [hy₂] at hb
  filter_upwards [hd, (incident_cont o F G r)|>.continuousAt (x := y) |>.eventually (ball_mem_nhds (incident o F G r y) hδ),
    (incident_cont o F G (!r))|>.continuousAt (x := y) |>.eventually (ball_mem_nhds (incident o F G (!r) y) hη)] with u hu hu₁ hu₂
  refine ⟨⟨hu.1,(hβ _).trans hu.2⟩,?_⟩
  intro w hw r' l hl' s hs hs' hbad
  have ha (q : Bool) : (orient w q).col 0 = incident o F G q u :=
    orient_start (coord_ball hw) hw q
  by_cases eq : r' = r
  · subst r'
    obtain ⟨hlab,hfail⟩ := hf (orient w r) (by rw [ha];exact hu₁)
    obtain ⟨hj,_,hh⟩ := hfail l hl' s hs (hs'.trans_le (min_le_left _ _)) hbad
    refine ⟨hj,?_⟩
    rw [← actual hlab,ha] at hh
    exact hh
  have e : r' = !r := by cases r' <;> cases r <;> first | rfl | contradiction
  subst r'
  exact (hbad (weaken_margin ((hb (orient w (!r)) (by rw [ha];exact hu₂)).2 l (by omega))
    (hs'.le.trans (min_le_right _ _)))).elim

end Flows.Billiards3D.Section.Polygon
end
