import Flows.Billiards3D.Chains.GridUnion
import Flows.Billiards3D.Chains.GridGiant
/-! # Loss of mass from routing around exceptional cells -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : X → X → Prop} {A B S : Set X} {a b : X}
open Grid
variable {k : ℕ} {Q : Vertex k → Set X} {ε L U : ℝ}

theorem cluster [Nonempty X]
    (sym : ∀ {x y}, R x y → R y x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (hk : 0 < k) (hc : S ⊆ ⋃ i, Q i)
    (hq : ∀ i, MeasurableSet (Q i)) (hm : BoundedOverlap Finset.univ Q 16)
    (hl : 0 < L) (hu : 0 < U)
    (h₁ : ∀ i j, adj i j → L ≤ μ.real (Q i ∩ Q j))
    (h₂ : ∀ i, μ.real (Q i) ≤ U)
    (he : 0 < ε) (hv : ε * U < L)
    (ha : ∀ i, 0 < μ.real (Q i \ B) → Full μ R (Q i \ B)) :
    ∃ a, μ.real (S \ {x | R a x}) ≤ μ.real B +
      64 * k * μ.real (exceptional μ Finset.univ Q B ε) * (U/L) := by
  classical
  let D := Finset.univ.filter fun i => ε * μ.real (Q i) ≤ μ.real (Q i ∩ B)
  have hlow (i) : L ≤ μ.real (Q i) := by
    simpa using h₁ i i (fun _ => ⟨by omega,by omega⟩)
  have hd (i) (hi : i ∉ D) : μ.real (Q i ∩ B) < ε * μ.real (Q i) := by
    simpa [D] using hi
  obtain ⟨G,hG,hcard,hp⟩ := giant hk D
  have ho (i j) (hi : i ∉ D) (hij : adj i j) :=
    overlap_good (μ:=μ) hv h₂ he h₁ i j hij (hd i hi)
  obtain ⟨a,h⟩ := via_paths (R:=R) (μ:=μ) (Q:=Q) (B:=B) sym tr hG hp
    (fun i hi => ha i (by simpa using ho i i hi (fun _ => ⟨by omega,by omega⟩)))
    (fun i j hs => ho i j hs.1 hs.2.2)
  refine ⟨a,(patch_cost hc h₂ h).trans (add_le_add le_rfl ?_)⟩
  have hc' : ((Gᶜ).card : ℝ) ≤ 4*k*(D.card:ℝ) := by exact_mod_cast hcard
  have hcost : D.card*L ≤ μ.real (exceptional μ Finset.univ Q B ε) * 16 :=
    count_cost hq hm hlow D
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hl).mpr
  calc
    _ ≤ (4*k*D.card)*U*L := by gcongr
    _ = 4*k*(D.card*L)*U := by ring
    _ ≤ 4*k*(μ.real (exceptional μ Finset.univ Q B ε)*16)*U := by gcongr
    _ = _ := by ring

end Patch
end Flows.Billiards3D.Section.Polygon
end
