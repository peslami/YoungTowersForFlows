import Flows.Billiards3D.ExceptionalVolume.Vanishing
import Flows.Billiards3D.ExceptionalVolume.Shape
/-! # Exceptional volume in transverse charts -/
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

variable {ι : Type*} {v : X} {l : Fin T.k}

theorem exceptional_from_sheet (hT : T.FiniteHorizon) (he : 0 < e)
    (ha : 0 < α) (hk : 0 < K) (hε : 0 < ε) (hM : 0 ≤ M)
    (hs : OneSheet T m e D c α K (ε/2) n₀) (hv : Region T m F G e n₀ V) :
    UniformSmall (ι:=ι) (Covering T m F G V D c M) fun h I Q =>
      (T.muFlat (offset T)).real (exceptional (T.muFlat (offset T)) I Q (rejected T α (K*h)) ε) := by
  refine exceptional_of_vanishing (n₀:=n₀) hT ha hk hε hM (fun _ _ _ h => h.good) ?_
  rintro N _ ⟨j,r⟩ _ h I Q ht _ hc l b
  filter_upwards [generic_ae b] with v hg
  by_contra hbad
  obtain ⟨φ,hφ,hfreq⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  exact persistent_impossible (l:=l) (j:=j) (r:=r) (N:=N) hT he hs hv hg
    (ht.comp hφ.tendsto_atTop) (fun n => hc (φ n)) (fun n => not_not.mp (hfreq n))

theorem uniform_exceptional_volume (hT : T.FiniteHorizon) (he : 0 < e)
    (hD : 0 < D) (hc : 0 < c) (ha : 0 < α) (hk : 0 < K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m : Fin T.k, OneSheet T m e D c α K (ε/2) n₀ ∧
      ∀ (F G : Frame) (V : Set (Y)), Region T m F G e n₀ V → ∀ M : ℝ, 0 ≤ M →
      UniformSmall (ι:=ι) (Covering T m F G V D c M) fun h I Q =>
        (T.muFlat (offset T)).real (exceptional (T.muFlat (offset T)) I Q (rejected T α (K*h)) ε) := by
  choose n hn using fun m : Fin T.k => one_sheet_at hT m he hD hc ha hk (half_pos hε)
  let n₀ := Finset.univ.sup n
  refine ⟨n₀,fun m => ?_⟩
  have hle : n m ≤ n₀ := Finset.le_sup (f:=n) (Finset.mem_univ m)
  have hs : OneSheet T m e D c α K (ε/2) n₀ := by
    intro F G V hv
    exact hn m (V:=V) (F:=F) (G:=G) ⟨hv.compact,hv.bounded,hv.incidence,
      fun u hu r j hj => hv.regular u hu r j (hj.trans_le hle)⟩
  exact ⟨hs,fun _ _ _ hv _ hM => exceptional_from_sheet hT he ha hk hε hM hs hv⟩

def CubeFamily (T : Table) (m : Fin T.k) (F G : Frame) (V : Set (Y))
    (M h : ℝ) (I : Finset ι) (Q : ι → Set (X)) : Prop :=
  BoundedOverlap I Q M ∧ ∀ l ∈ I, ∃ W u, MeasurableSet W ∧ W ⊆ V ∧
    openCube u h ⊆ W ∧ W ⊆ closedCube u h ∧ Q l = box T m F G W

theorem exceptional_cubes (hT : T.FiniteHorizon) (he : 0 < e)
    (ha : 0 < α) (hk : 0 < K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (m : Fin T.k) (F G : Frame) (V : Set (Y)), Region T m F G e n₀ V →
      ∀ M : ℝ, 0 ≤ M → UniformSmall (ι:=ι) (CubeFamily T m F G V M) fun h I Q =>
        (T.muFlat (offset T)).real (exceptional (T.muFlat (offset T)) I Q (rejected T α (K*h)) ε) := by
  obtain ⟨n,hn⟩ := uniform_exceptional_volume (ι:=ι) hT he (D:=4) (by norm_num)
    cubeCoeff_pos ha hk hε
  refine ⟨n,?_⟩
  intro m F G V hv M hM δ hδ
  filter_upwards [(hn m).2 F G V hv M hM δ hδ,self_mem_nhdsWithin] with h hh hp
  rintro I Q ⟨ho,hq⟩
  refine hh I Q ⟨ho,?_⟩
  intro i hi
  obtain ⟨W,u,hm,hw,hl,hu,heq⟩ := hq i hi
  obtain ⟨h₁,h₂⟩ := cube_bounds hp hm hl hu
  exact ⟨W,⟨hm,hw,h₁,h₂⟩,heq⟩
end Flows.Billiards3D.Section.Polygon
end
