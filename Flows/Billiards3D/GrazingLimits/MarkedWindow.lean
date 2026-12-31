import Flows.Billiards3D.GrazingLimits.OriginFree
import Flows.Billiards3D.GrazingLimits.ContactSole

/-! # Recenter at the original collision and identify the unique incoming mark -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

variable {j : ℕ} {v : X} {d : Fin T.k}

theorem orient_twice (w : Orbit T) (r : Bool) : orient (orient w r) r = w := by
  cases r <;> simp [orient,Orbit.rev_rev]

theorem orient_other (w : Orbit T) (r : Bool) : orient w (!r) = (orient w r).rev := by
  cases r <;> simp [orient,Orbit.rev_rev]

theorem undo_center (hT : T.FiniteHorizon) (w : Orbit T) (r : Bool) (j : ℕ) :
    undoFlight T r j (w.atSection 0) = (orient (w.shift (-j)) r).atSection 0 := by
  rw [undo_eq hT,Orbit.shifted _ hT]
  cases r <;> simp [orient,Orbit.rev,Orbit.shift]

theorem shift_converges (h : Converges a x z) (j : ℕ) :
    Converges (fun n => (a n).shift (-j)) (fun l => x (-j + l)) (fun l => z (-j + l)) :=
  ⟨fun _ => h.position _,fun _ => h.label _⟩

theorem no_central (hp : state x 0 ∈ T.MPos)
    (ht : TangentAt T x 0 0 b) : False := by
  obtain ⟨_,l,m,hs,hp'⟩ := hp
  have e := ht.sphere
  have f := ht.perp
  rw [zero_smul,add_zero] at e f
  have eq : b = (l,m) := Table.obstacle_unique e hs
  subst b
  exact hp'.ne' f

theorem opposite_sole (h : Converges a x z) (hm : Sole T x j b) :
    ∃ i : ℤ, i < 0 ∧ Sole T (fun l => x (-l)) i b := by
  obtain ⟨t,_,ht,hf⟩ := hm
  obtain ⟨hr,he⟩ := h.reverse_mark ht
  have hn : FreeBoth T (flow0 (length x j-t) (state (fun k => x (-k)) (-j-1))) := by
    rw [he]
    exact ⟨hf.2,by simp only [neg_neg];exact hf.1⟩
  rcases h.reversed.normalize_mark hr hn with hl|hl
  · refine ⟨_,?_,hl.2⟩; omega
  refine ⟨_,?_,hl.2⟩; omega

/-- The signed test must be on the actual segment. In the endpoint case
the incoming mark can move back by one index. -/
theorem marked_window (h : Converges a x z) (hv : Generic T b v)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (he : ∀ n, (a n).col j = exitLine d b v (s n))
    (ht : ∀ n, |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col j)| < s n ∧
      (a n).col j ∈ closeFlight b (s n))
    (hp : state x 0 ∈ T.MPos) : ∃ l : ℕ, l ≤ j ∧ j ≤ l+1 ∧ Sole T x l b := by
  have hy : state x j = exitLine d b v 0 :=
    tendsto_nhds_unique (h.state_limit j) ((((exit_cont d b v).tendsto _).comp hs).congr
      (fun n => (he n).symm))
  obtain ⟨t,h₁,h₂,h₃⟩ := h.grazing_of_slab hs ht
  have ht' : TangentAt T x j t b := ⟨h₁,h₂,h₃⟩
  rcases h.normalize_mark ht' (mark_origin hv hy ht') with hl|hl
  · exact ⟨j,le_rfl,by omega,hl.2⟩
  cases j with
  | zero =>
    rw [hl.1,Nat.cast_zero] at ht'
    exact (no_central hp ht').elim
  | succ j =>
    refine ⟨j,by omega,le_rfl,?_⟩
    simpa using hl.2

end Flows.Billiards3D.Section.Polygon
end
