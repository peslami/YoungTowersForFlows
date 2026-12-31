import Flows.Billiards3D.Coding.PeriodicTransfer
/-! # From symbolic link saturation to a common value on all scatterers -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

/-- Each forward translate may have its own prescribed conull set. -/
theorem constant_mass (hT : T.FiniteHorizon) {A : Set (ℤ → Alphabet T)}
    (ha : MeasurableSet A)
    (hs : ∀ l : ℕ, ∃ S : Set (ℤ → Alphabet T), MeasurableSet S ∧ (∀ᵐ w ∂mass hT, w ∈ S) ∧
      ∀ w ∈ S, ∀ u ∈ S, (∃ back, ∀ᶠ n in atTop, w (signedIndex back n) = u (signedIndex back n)) →
      (advance^[l] w ∈ A ↔ advance^[l] u ∈ A)) :
    mass hT A = 0 ∨ mass hT A = 1 := by
  rw [mass, Measure.map_apply (code_meas hT) ha]
  apply Visibility.global_names hT (Visibility.connected hT) (Visibility.connected_graph_with_walks hT).2.2
    (ha.preimage (code_meas hT)) (code_periodic hT A)
  intro i l
  obtain ⟨S,hm,hf,hsat⟩ := hs l
  let Y := base T ∩ code hT ⁻¹' S
  have hy : MeasurableSet Y := (base_meas hT).inter (hm.preimage (code_meas hT))
  have hyv : ∀ᵐ x ∂T.mu, x ∈ Y :=
    (base_ae hT).and ((ae_map_iff (code_meas hT).aemeasurable hm).mp hf)
  let f (x : X) := advance^[l] (code hT x) ∈ A
  have hlink : ∀ x ∈ Y, ∀ y ∈ Y, Link T x y → f x = f y := by
    intro x hx y hy' hxy
    obtain ⟨w,rfl⟩ := (clear_iff hT x).mp hx.1.1
    obtain ⟨u,rfl⟩ := (clear_iff hT y).mp hy'.1.1
    exact propext (hsat _ hx.2 _ hy'.2 (link_agree hT hxy))
  obtain ⟨P,hP⟩ := along_links ((collision_chains hT hy hyv).2 i) hlink
  refine ⟨P,?_⟩
  filter_upwards [hP,code_ae hT l] with x hx he
  intro hi
  rw [mem_preimage, he, ← advance_iter]
  exact Iff.of_eq (hx hi)

end Flows.Billiards3D.Section.Polygon.Coding
end
