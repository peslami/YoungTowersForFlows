import Flows.Billiards3D.Connectivity.FluxSupport
import Flows.Billiards3D.Connectivity.Branch
import Flows.Billiards3D.LocalErgodicity.Relift
/-! # One prefix for the finitely many scatterers -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)
open Passage
variable {x : Positions} {a : ℕ → Orbit T} {w : Word T} {p : X}

def High (T : Table) (e : ℝ) (n : ℕ) :=
  ∀ p ∈ T.MPos, 2*e ≤ ⟪p.2,T.nrm p.1⟫ →
  RegularPrefix T p n → RegularPrefix T (T.star p) n →
  ∀ Y : Set (X), (∀ᵐ x ∂T.muFlat (offset T), x ∈ Y) →
  ∃ S, IsPeriodic S ∧ Full (T.muFlat (offset T)) (Chain T Y) S ∧
    ∀ᶠ y in 𝓝[T.MPos] p, flow0 (offset T) y ∈ S

theorem high_region (hT : T.FiniteHorizon) (he : 0 < e) : ∃ n, High T e n := by
  choose n hn using fun m : Fin T.k => regular hT m he
  refine ⟨Finset.univ.sup n,?_⟩
  intro p hp hi hf hb Y hy
  obtain ⟨m,d,hx,_⟩ := hp.2
  have hle : n m ≤ Finset.univ.sup n := Finset.le_sup (f:=n) (Finset.mem_univ m)
  obtain ⟨F,G,V,h,hv,hh,hs,hc⟩ := chart_near (n:=n m) hT hp (m:=m) (d:=d) hx he hi
    (fun j hj => hf j (hj.trans_le hle)) (fun j hj => hb j (hj.trans_le hle))
  exact ⟨_,box_periodic T m F G _,hn m hv hh hs hy,hc⟩

theorem turn_high (_hT : T.FiniteHorizon) (he : High T e n) (hp : p ∈ T.MPos)
    (hi : 2*e ≤ ⟪p.2,T.nrm p.1⟫)
    (hf : RegularPrefix T p n) (hb : RegularPrefix T (T.star p) n)
    (b : Bool) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y) :
    ∃ S, IsPeriodic S ∧ Full (sectionMass) (Chain T Y) S ∧
      ∀ᶠ y in 𝓝[T.MPos] (turn T b p), flow0 (offset T) y ∈ S := by
  cases b
  · exact he p hp hi hf hb Y hy
  have h := Table.MPos_subset_M hp
  exact he _ (Table.star_mem_MPos hp) (by rw [Table.inner_star h];exact hi) hb
    (by rw [Table.star_star h];exact hf) Y hy

theorem local_pull (hT : T.FiniteHorizon) (hp : p ∈ T.MPos) (b : Bool) (j : ℕ)
    (hc : ContinuousWithinAt (T.F^[j]) T.MPos (turn T b p))
    (hY : IsPeriodic Y) {S : Set (X)} (hs : IsPeriodic S)
    (hf : Full (sectionMass) (Chain T (sectionCore T Y)) S)
    (hn : ∀ᶠ y in 𝓝[T.MPos] (turn T b (T.F^[j] (turn T b p))), flow0 (offset T) y ∈ S) :
    ∃ U ∈ 𝓝 p, Full (sectionMass) (Chain T Y) (flow0 (offset T) '' U) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((branch hT hp b j hc).eventually hn)
  let i : ℤ := if b then -(j:ℤ) else j
  refine ⟨U,hU,sectionIterate T (-i) a,?_⟩
  filter_upwards [relift hT hY i hs ha,regularSection_ae hT] with v hv hv' hv''
  obtain ⟨w,rfl⟩ := hv'
  obtain ⟨y,hy,he⟩ := hv''
  rw [w.shifted hT] at he
  have eq := (shift_emb _).injective he
  subst y
  apply Chain.mono _ (sectionCore_sub hT)
  apply hv
  unfold i
  rw [← turn_flight hT b j w]
  exact hu ⟨hy,w.outgoing 0⟩

end Patch
end Flows.Billiards3D.Section.Polygon
end
