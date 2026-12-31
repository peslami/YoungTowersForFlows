import Flows.Billiards3D.Visibility.FlightLift
/-! # A minimum across any nontrivial split of quotient labels -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

def gap (T : Table) (i : Fin T.k) (b : Label T) :=
  ‖T.ctr i 0 - T.ctr b.1 b.2‖ - (T.radius i + T.radius b.1)

theorem gap_pos (h : i ≠ j) : 0 < gap T i (j,e) := by
  have hd := T.disjoint i j 0 e (fun he => h (congrArg Prod.fst he))
  rw [dist_eq_norm] at hd
  exact sub_pos.mpr hd

/-- The choice of the first lift is immaterial. -/
theorem gap_translate (T : Table) (i j : Fin T.k) (d e : Fin 3 → ℤ) :
    gap T i (j,e-d) =
      ‖T.ctr i d - T.ctr j e‖ - (T.radius i + T.radius j) := by
  have he : T.ctr i d - T.ctr j e = T.ctr i 0 - T.ctr j (e-d) := by
    have h₁ := Table.ctr_add_lattice (T:=T) j (e-d) d
    have h₂ := Table.ctr_add_lattice (T:=T) i 0 d
    rw [sub_add_cancel] at h₁
    rw [zero_add] at h₂
    rw [h₂,h₁,add_sub_add_right_eq_sub]
  rw [he]
  rfl

variable {S : Set (Fin T.k)}

theorem bounded_gaps (T : Table) (b : ℝ) :
    {p : Fin T.k × Label T | gap T p.1 p.2 ≤ b}.Finite := by
  let A (i : Fin T.k) := {a : Label T | ‖T.ctr i 0 - T.ctr a.1 a.2‖ ≤ b + (T.radius i + T.radius a.1)}
  have ha (i : Fin T.k) : (A i).Finite := T.finite_near _ (fun j => b + (T.radius i + T.radius j))
  apply (finite_iUnion (fun i => (ha i).image (Prod.mk i))).subset
  rintro ⟨i,a⟩ h
  refine mem_iUnion.mpr ⟨i,a,?_,rfl⟩
  change ‖T.ctr i 0 - T.ctr a.1 a.2‖ ≤ b + (T.radius i + T.radius a.1)
  rw [← sub_le_iff_le_add]
  exact h

theorem minimum_gap (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∃ i ∈ S, ∃ j ∉ S, ∃ e : Fin 3 → ℤ,
      ∀ a ∈ S, ∀ b ∉ S, ∀ d f : Fin 3 → ℤ,
        gap T i (j,e) ≤ ‖T.ctr a d - T.ctr b f‖ - (T.radius a + T.radius b) := by
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := hSc
  let L := gap T a (b,0)
  let A := {p : Fin T.k × Label T | gap T p.1 p.2 ≤ L ∧ p.1 ∈ S ∧ p.2.1 ∉ S}
  have hf : A.Finite := (bounded_gaps T L).subset fun _ h => h.1
  have hn : A.Nonempty := ⟨(a,b,0),le_rfl,ha,hb⟩
  obtain ⟨⟨i,j,e⟩,⟨hl,hi,hj⟩,hm⟩ := Set.exists_min_image A (fun p => gap T p.1 p.2) hf hn
  refine ⟨i,hi,j,hj,e,?_⟩
  intro c hc r hr d f
  rw [← gap_translate]
  rcases le_total (gap T c (r,f-d)) L with hu|hu
  · exact hm (c,r,f-d) ⟨hu,hc,hr⟩
  exact hl.trans hu
end Flows.Billiards3D.Section.Polygon.Visibility
