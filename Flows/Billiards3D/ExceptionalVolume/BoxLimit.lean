import Flows.Billiards3D.ExceptionalVolume.OneSheet
import Flows.Billiards3D.ExceptionalVolume.IndicatorLimit
/-! # From a tested line to the original member of an exceptional box -/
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

variable {ι : Type*} {I : Finset ι} {Q : ι → Set (X)}
structure Covering (T : Table) (m : Fin T.k) (F G : Frame) (V : Set (Y))
    (D c M h : ℝ) (I : Finset ι) (Q : ι → Set (X)) : Prop where
  overlap : BoundedOverlap I Q M
  boxes : ∀ l ∈ I, ∃ W, Shape V D c h W ∧ Q l = box T m F G W

theorem Covering.good (hc : Covering T m F G V D c M h I Q) :
    (∀ i ∈ I, MeasurableSet (Q i)) ∧ BoundedOverlap I Q M ∧ (∀ i ∈ I, IsPeriodic (Q i)) := by
  refine ⟨?_,hc.overlap,?_⟩
  · intro i hi
    obtain ⟨W,hw,he⟩ := hc.boxes i hi
    rw [he]; exact box_meas _ _ _ _ hw.measurable
  · intro i hi
    obtain ⟨W,_,he⟩ := hc.boxes i hi
    rw [he];exact box_periodic _ _ _ _ _

def crowded (T : Table) (m : Fin T.k) (F G : Frame)
    (α K ε h : ℝ) (N : ℕ) (W : Set (Y)) :=
  ε * (T.muFlat (offset T)).real (box T m F G W) ≤
    (T.muFlat (offset T)).real (box T m F G W ∩ earlyBad T α (K*h) N)

theorem recover_box (hT : T.FiniteHorizon) (hc : Covering T m F G V D c M h I Q)
    (hw : w.atSection 0 ∈ exceptional (T.muFlat (offset T)) I Q (earlyBad T α (K*h) N) ε) :
    ∃ W y d, Shape V D c h W ∧ y ∈ W ∧ crowded T m F G α K ε h N W ∧
      w.ball 0 = (m,d) ∧ w.col 0 = coordAt (T:=T) (m,d) F G y := by
  obtain ⟨l,hl,hq,hx⟩ := mem_exceptional.mp hw
  obtain ⟨W,hW,he⟩ := hc.boxes l hl
  rw [he] at hq hx
  obtain ⟨d,u,⟨p,⟨y,hy,rfl⟩,rfl⟩,he'⟩ := mem_iUnion.mp hx
  exact ⟨W,y,d,hW,hy,hq,lift_coord hT he'.symm⟩

theorem oriented_label (w : Orbit T) (r : Bool) : (orient w r).ball 0 = w.ball 0 := by
  cases r <;> simp [orient,Orbit.ball_rev]

theorem center_limit {S : ℕ → Y} {d : ℕ → Fin 3 → ℤ}
    (hx : Converges a x z) (ht : Tendsto S atTop (𝓝 y))
    (he : ∀ n, (orient (a n) r).ball 0 = (m,d n))
    (hc : ∀ n, (orient (a n) r).col 0 = coordAt (T:=T) (m,d n) F G (S n)) :
    ∃ v : Fin 3 → ℤ, state x 0 = incident (T:=T) (m,v) F G r y ∧
      state (fun i => x (-i)) 0 = incident (T:=T) (m,v) F G (!r) y := by
  refine ⟨(z 0).2,?_,?_⟩
  · apply tendsto_nhds_unique (hx.state_limit 0)
    refine (((incident_cont _ _ _ _).tendsto _).comp ht).congr' ?_
    filter_upwards [hx.label 0] with n hn
    have hd := congrArg Prod.snd ((he n).symm.trans ((oriented_label _ _).trans hn))
    have h := orient_start (he n) (hc n) r
    rw [orient_twice] at h
    change d n = _ at hd
    rw [← hd]
    exact h.symm
  · apply tendsto_nhds_unique (hx.reversed.state_limit 0)
    refine (((incident_cont _ _ _ _).tendsto _).comp ht).congr' ?_
    filter_upwards [hx.label 0] with n hn
    have hd := congrArg Prod.snd ((he n).symm.trans ((oriented_label _ _).trans hn))
    have h := orient_start (he n) (hc n) (!r)
    rw [orient_other,orient_twice] at h
    change d n = _ at hd
    rw [← hd]
    exact h.symm

end Flows.Billiards3D.Section.Polygon
end
