import Flows.Billiards3D.LocalErgodicity.CompactApproximation
import Flows.Billiards3D.Chains.Patch

/-! # Prescribed sets of representatives without periodicity -/
open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Patch
variable {T : Table}
local notation "X" => E3 × E3
variable {x y : X} {Y : Set (X)}

/-- Changing the representative at each end preserves the common index and
the original half-orbit witness. -/
theorem edge_representatives (h : Edge T x y) (d e : Fin 3 → ℤ) :
    Edge T (tshift d x) (tshift e y) := by
  obtain ⟨w,u,back,j,a,b,h,rfl,rfl⟩ := h
  refine ⟨w,u,back,j,a+d,b+e,h,?_,?_⟩ <;> simp only [tshift,lattice_add,add_assoc]

/-- At a concatenation choose one permitted lift of the shared vertex
and use it in both shorter chains. -/
theorem chain_representatives (h : Chain T (Hopf.copies Y) x y)
    {d e : Fin 3 → ℤ} (hx : tshift d x ∈ Y) (hy : tshift e y ∈ Y) :
    Chain T Y (tshift d x) (tshift e y) := by
  induction h generalizing d e with
  | single _ _ he => exact .single hx hy (edge_representatives he d e)
  | trans h _ ih ik =>
    obtain ⟨f,hf⟩ := mem_iUnion.mp h.ends.2
    exact (ih (e:=f) hx hf).trans (ik (d:=f) hf hy)

theorem reduce_Y (_hT : T.FiniteHorizon) (hm : MeasurableSet Y)
    (hy : ∀ᵐ x ∂T.muFlat (offset T), x ∈ Y) :
    ∃ Z, MeasurableSet Z ∧ IsPeriodic Z ∧ (∀ᵐ x ∂T.muFlat (offset T), x ∈ Z) ∧
      ∀ S, Full (T.muFlat (offset T)) (Chain T Z) S →
        Full (T.muFlat (offset T)) (Chain T Y) S := by
  refine ⟨Hopf.copies Y,Hopf.copies_meas hm,Hopf.copies_periodic Y,?_,?_⟩
  · exact hy.mono fun x hx => mem_iUnion.mpr ⟨0,by simpa [tshift,lattice_zero] using hx⟩
  rintro S ⟨a,ha⟩
  by_cases h : a ∈ Hopf.copies Y
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    refine ⟨tshift d a,?_⟩
    filter_upwards [ha,hy] with x hx hx' hs
    have he : tshift 0 x = x := by simp [tshift,lattice_zero]
    have hc := chain_representatives (hx hs) (d:=d) (e:=0) hd (he.symm ▸ hx')
    rwa [he] at hc
  exact ⟨a,ha.mono fun _ hx hs => (h (hx hs).ends.1).elim⟩
end Flows.Billiards3D.Section.Polygon.Patch
